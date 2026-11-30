/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Applications
public import QLStatement.P01.Lemmas.States.Circuits
public import QLStatement.Base.Tie.Run.Composition
import QL.Comb.Fun
import QL.P01.Sharp.Circuit.Decoder
import QL.P01.Twostep.BarnesWall
import QL.P01.Witness.Inputs
import QL.Text.Alg.Vegas.Composition
import QL.P01.Claims.Isometries
import QL.Data.ZModule.Vectors
import QL.P01.LongCircuits.Bridge
import QL.P01.Sharp.Circuit.Trusted
import QL.P01.Exchange.Flags.Orders

/-! # Paper 1, Part 5 (with Lemmas A.11 and 23.3): circuits have inputs; the hypotheses on isometries, groups, orders
and flags can be met -/

public section

namespace QL.Consistency

open Filter Matrix Module NumberField IntLat Pair
open scoped Pointwise ComplexOrder

variable {r : ℕ}

/-! ## Circuits -/

/-- `WritesCircuit`: what is written determines the numbers of further qubits and of words, and the gates. -/
theorem written_unique {𝒢 : GateSet} {W : Crypto.Prog Empty Empty} {ps : List ℕ} {input : List Crypto.Word}
    {T a a' w w' n n' : ℕ} {U : List (Placed n 𝒢.Gate)} {U' : List (Placed n' 𝒢.Gate)}
    (h : Prints W ps input T (a, w, U)) (h' : Prints W ps input T (a', w', U')) : (a, w, enc U) = (a', w', enc U') :=
  Says.unique (y := (a, w, enc U)) (y' := (a', w', enc U')) h.2 h'.2

/-- Lemma A.11: every positive definite form has a width that is admitted. -/
theorem eventually_exists_kleinInput {G : Matrix (Fin r) (Fin r) ℚ} (hG : G.PosDef) (aSq ε : ℚ) :
    ∀ᶠ β in atTop, ∃ x : KleinInput r β aSq ε, x.G = G := by
  obtain ⟨s, wide⟩ := (Set.finite_range fun i => aSq * gsSq G i).bddAbove
  exact (eventually_ge_atTop _).mono fun _ bits => ⟨⟨G, s, hG, fun i => wide ⟨i, rfl⟩, bits⟩, rfl⟩

/-- The multiples of the unit vectors are a frame for the standard form. -/
private theorem isFrame_single {c : ℚ} (hc : c ≠ 0) {L : Submodule ℤ (Fin r → ℚ)} (mem : ∀ i, Pi.single i c ∈ L) :
    Pair.IsFrame 1 L (fun i : Fin r => Pi.single i c) (c ^ 2 : ℚ) := by
  refine ⟨Fintype.card_fin r, mem, ?_,
    fun i => Rat.cast_le.2 ((quad_gs_le .one _ i).trans_eq (by simp [quad_apply, sq]))⟩
  convert (Pi.linearIndependent_single_one (Fin r) ℚ).units_smul fun _ => .mk0 c hc using 2
  simp [← Pi.single_smul]

/-- Theorem 34.3: `L = ℤ^r` and `M = 8 ℤ^r`. -/
theorem eventually_nonempty_copyData (r : ℕ) : ∀ᶠ β in atTop, Nonempty (Iso.CopyData r β 1) := by
  let B (i : Fin r) : Fin r → ℚ := Pi.single i 8
  have inside : Submodule.span ℤ (Set.range B) ≤ (4 : ℤ) • ℤ^r :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ⟨(2 : ℤ) • Pi.single i 1,
      Submodule.smul_mem _ _ (single_mem_integerVectors i), by ext j; simp [B, Pi.single_apply]; split <;> norm_num⟩)
  have dual (i) : Pi.single i (1 / 8 : ℚ) ∈ Pair.sharp 1 (.span ℤ (Set.range B)) := by
    refine (Submodule.span_le (p := .comap (((1 : Matrix _ _ _).bilin _).restrictScalars ℤ) 1)).2
      (Set.range_subset_iff.2 fun j => ?_)
    exact Submodule.mem_one.2 ⟨if i = j then 1 else 0, by rcases eq_or_ne i j with rfl | ne <;> simp [B, *]⟩
  refine (eventually_ge_atTop _).mono fun _ bits => ⟨⟨1, B, [], _, fun i => Pi.single i (1 / 8), .one,
    (isFrame_single (L := ⊤) (by norm_num) fun _ => trivial).indep, inside, nofun,
    by simpa using isFrame_single one_ne_zero single_mem_integerVectors, ⟨1 / 8, by norm_num, ?_, by simp⟩, bits⟩⟩
  convert isFrame_single (by norm_num) dual using 1
  norm_num

/-- Theorems 36.3 and 37.14, Corollary 36.5: the pair `ℤ^r ⊆ (ℤ^r)♯` is an input; `ValidTwo` contains `ValidSplit` and
`Valid`. -/
theorem eventually_exists_genData (hr : 1 ≤ r) : ∃ p : GenPar, ∀ᶠ β in atTop, p.Within r β ∧
    Nonempty (GenData (.fin r) r β p (·.ValidTwo r)) := by
  have data : Sharp.UnitsData 1 (1 : Matrix (Fin r) (Fin r) ℤ) 1 :=
    ⟨hr, le_rfl, isForm_scalar one_pos, by simp, fun i => by
      simp [Matrix.map_one, gsSq_one]⟩
  have valid := data.validTwo hr le_rfl ((rank_le_width _).trans_eq (by simp))
  exact ⟨_, (eventually_ge_atTop _).mono fun _ bits =>
    ⟨GenQuery.par_within bits, ⟨GenCall.data (q := ⟨r, .fin r, _⟩) valid.1.1 valid bits⟩⟩⟩

/-! ## Isometries -/

/-- Remark 41.7: the lattice `L_l` with its complex structure, in a basis. -/
theorem exists_complex (l : ℕ) : ∃ (G : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℤ) (J : Matrix _ _ ℚ)
    (φ : Matrix (Fin (2 ^ l)) (BW.Idx l) ℚ), IsIsometry (BW.form l) (BW.lat l) (ratM G) (integerVectors _) φ ∧
      J * φ = φ * BW.J l := by
  obtain ⟨E, φ, left, right, onto⟩ := exists_act_std (ι' := Fin (2 ^ l)) (BW.lat l) (by simp)
  have mem (i) : E *ᵥ Pi.single i 1 ∈ BW.lat l := onto.le (mulVec_mem_act (single_mem_integerVectors i))
  choose G hG using fun i j => Pair.mem_sharp.1 (BW.sharp_lat.1 (mem i)) _ (mem j)
  have gram : ratM (of G) = Eᵀ * (BW.form l * E) := Matrix.ext fun i j => by
    simpa [bilin_apply, mul_apply, dotProduct, mulVec, Pi.single_apply] using (hG i j).symm
  refine ⟨of G, φ * BW.J l * E, φ, ⟨?_, by rw [← onto, ← act_mul, left, act_one]⟩,
    by rw [Matrix.mul_assoc, right, Matrix.mul_one]⟩
  rw [gram, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, right]
  simp

/-- Remark 39.9: for every CM-field the module `𝓞^u` with the standard form is an input. -/
theorem exists_module {n : ℕ} (u : ℕ) (K : Type) [Field K] [NumberField K] [IsCMField K] (b : Basis (Fin n) ℤ (𝓞 K)) :
    ∃ (M : Fin n → Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) (H : Matrix (Fin u) (Fin u) (Fin n → ℚ))
      (g : Fin u → Fin u × Fin n → ℚ),
      let bar := IsCMField.complexConj K
      let elem (c : Fin n → ℚ) : K := ∑ l, c l • (b l : K)
      let h := H.map elem
      let gen (t : Fin u) (i : Fin u) : K := elem fun l => g t (i, l)
      (∀ s t, b s * b t = ∑ i, M s i t • b i) ∧ (∀ t, bar (b t) = ∑ i, B i t • (b i : K)) ∧
        Submodule.span K (Set.range gen) = ⊤ ∧ (∀ ψ : K →+* ℂ, (h.map ψ).PosDef) ∧
        ∃ φ : Submodule.span (𝓞 K) (Set.range gen) ≃ₗ[𝓞 K] (Fin u → 𝓞 K),
          ∀ x y, ∑ i, (φ x i : K) * bar (φ y i) = ∑ i, ∑ j, x.1 i * h i j * bar (y.1 j) := by
  let unit (i j : Fin u) (l : Fin n) : ℚ := if i = j then b.repr 1 l else 0
  have one (i j) : ∑ l, unit i j l • (b l : K) = (1 : Matrix _ _ K) i j := by
    have := congrArg (algebraMap (𝓞 K) K) (b.sum_repr 1)
    by_cases e : i = j <;> simp_all [unit, one_apply, Rat.smul_def]
  refine ⟨fun s => of fun i t => b.repr (b s * b t) i,
    of fun i t => b.repr (IsCMField.ringOfIntegersComplexConj K (b t)) i, of unit, fun t p => unit t p.1 p.2, ?_⟩
  intro bar elem h gen
  have form : h = 1 := Matrix.ext fun i j => by simpa [h, elem] using one i j
  have basis : gen = Pi.basisFun K (Fin u) := funext₂ fun i j => by
    simpa [gen, elem, one_apply, Pi.single_apply, eq_comm] using one i j
  have indep : LinearIndependent (𝓞 K) gen := basis ▸ (Pi.basisFun K _).linearIndependent.restrict_scalars' _
  have coordinate (x i) : ((Basis.span indep).equivFun x i : K) = x.1 i := by
    have := congrArg (·.1 i) ((Basis.span indep).sum_equivFun x)
    simpa [basis, Pi.single_apply, Algebra.smul_def] using this
  refine ⟨fun s t => ?_, fun t => ?_, basis ▸ (Pi.basisFun K _).span_eq, fun ψ => ?_, (Basis.span indep).equivFun,
    fun x y => ?_⟩
  · exact (b.sum_repr (b s * b t)).symm
  · simpa using congrArg (algebraMap (𝓞 K) K) (b.sum_repr (IsCMField.ringOfIntegersComplexConj K (b t))).symm
  · simpa [form, Matrix.map_one] using PosDef.one
  · simp only [coordinate, form, one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

/-! ## Composition of algorithms -/

/-- Lemma 23.3: a text that asks for `n` bits, which a second text gets from fair coins. -/
theorem composes_ask (n : ℕ) : Counting.Composes (S := coinSig) (S' := coinSig) ⊤ Laws.fair 1
    (.ask (S := coinSig ⊞ coinSig) (.inr n)) .ask (fun _ => ()) ⊤ ⊤ ⊤ 1 1 1 := by
  have mean {S : Interface} (O : S.Oracle) (q : S.Query) (N h r) (f : Run S (S.Answer q) → ℕ) {x : ℕ}
      (value : ∀ a, f ⟨some a, ⟨q, a⟩ :: h, r⟩ = x) : ∑' y, (Alg.ask q).run O N h r y * f y = x := by
    simp only [Alg.run, PMF.tsum_map_mul, value, PMF.tsum_mul_const]
  refine
    { gaussian q := ⟨fun _ _ _ _ => trivial, Set.singleton_nonempty _⟩
      answerable _ h := (h trivial).elim
      out _ _ _ _ _ _ _ := trivial
      outside O _ N := ⟨(mean O _ N _ _ _ fun _ => rfl).trans_le Nat.cast_one.le,
        fun _ => (mean O _ N _ _ _ fun _ => rfl).trans_le Nat.cast_one.le⟩
      inputs _ _ _ _ _ _ _ _ := trivial
      inside q _ := ⟨fun _ _ _ _ _ _ _ _ _ => trivial, fun O _ h r => by simp [Alg.run], fun O _ N h r => ?_⟩ }
  refine (mean O q N h r _ (x := Counting.cost 1 h + r + 1) fun _ => ?_).trans_le (by simp)
  simp [Counting.steps, Counting.cost, add_comm, add_left_comm]

open Iso

variable {m : ℕ}

/-! ## Absolutely irreducible groups -/

/-- Theorems 31.7 (b), (c) and 41.3 (b): the Barnes-Wall lattices of rank `4^j`, with `L = X♯`, are inputs. -/
theorem exists_absIrr {j : ℕ} (hj : 1 ≤ j) : ∃ (G : Matrix (Fin (4 ^ j)) (Fin (4 ^ j)) ℤ) (B : Matrix _ _ ℚ),
    IsOver G B ∧ Pair.AbsIrr (osh G) ∧ Pair.AbsIrr (tw G B) := by
  obtain ⟨G, bw, quotient, -⟩ := exists_barnesWall hj
  have irr := barnesWallSpans j hj G bw quotient
  obtain ⟨B, dual, over⟩ := exists_isOver (isBW bw).1
  exact ⟨G, B, over, irr, by unfold Iso.tw; rwa [dual]⟩

/-! ## Subgroups by generators -/

/-- A subgroup of a free abelian group of rank `N` has `N` generators. -/
private theorem exists_generators {M : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] {N : ℕ}
    (rank : finrank ℤ M = N) (P : Submodule ℤ M) : ∃ g : Fin N → M, rows g = P := by
  let b := finBasis ℤ P
  have le : finrank ℤ P ≤ N := rank ▸ P.finrank_le
  refine ⟨fun i => if h : i < finrank ℤ P then b ⟨i, h⟩ else 0,
    le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)) fun x hx => ?_⟩
  · split
    exacts [(b _).2, P.zero_mem]
  · have expand : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : M) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr ⟨x, hx⟩).symm
    exact expand ▸ Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.castLE le, by simp⟩)

/-- The group `2𝔯` has finitely many generators. -/
private theorem exists_matrices : ∃ l : List (Matrix (Fin m) (Fin m) ℚ),
    Submodule.span ℤ {X | X ∈ l} = (2 : ℤ) • Pair.nn (integerVectors _) (integerVectors _) :=
  ⟨_, span_ofFn_zgen ((Submodule.IsLattice.fg (A := ℚ)).of_le (Submodule.smul_le_self_of_tower ..))⟩

private theorem two_smul_le {M : Type} [AddCommGroup M] (r : Submodule ℤ M) : (2 : ℤ) • r ≤ r :=
  Submodule.smul_le_self_of_tower ..

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Submodule ℤ (ι → ℚ)} {A : Submodule ℤ (Matrix ι ι ℚ)}

private theorem two_mul_le (h : A ≤ Pair.nn L L) : (2 : ℤ) • Pair.nn L L * A ≤ (2 : ℤ) • Pair.nn L L := by
  refine Submodule.mul_le.2 ?_
  rintro _ ⟨X, hX, rfl⟩ Y hY
  exact ⟨X * Y, Pair.mul_mem_nn hX (h hY), (smul_mul_assoc ..).symm⟩

private theorem mul_two_le (h : A ≤ Pair.nn L L) : A * (2 : ℤ) • Pair.nn L L ≤ (2 : ℤ) • Pair.nn L L := by
  refine Submodule.mul_le.2 ?_
  rintro X hX _ ⟨Y, hY, rfl⟩
  exact ⟨X * Y, Pair.mul_mem_nn (h hX) hY, (mul_smul_comm ..).symm⟩

end

/-- A group `𝔮` with `2𝔯 ⊊ 𝔮 ⊆ 𝔯` and `𝔮² ⊆ 2𝔯`, by generators: `2𝔯` and a matrix unit off the diagonal. -/
private theorem exists_larger (hm : 2 ≤ m) : ∃ l : List (Matrix (Fin m) (Fin m) ℚ),
    let r := Pair.nn ℤ^m (integerVectors _); let q := Submodule.span ℤ {X | X ∈ l}
    (2 : ℤ) • r < q ∧ q ≤ r ∧ q * q ≤ (2 : ℤ) • r := by
  obtain ⟨z, hz⟩ := exists_matrices (m := m)
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  let E : Matrix (Fin m) (Fin m) ℚ := single i j 1
  have unit : Submodule.span ℤ {E} ≤ Pair.nn (integerVectors _) (integerVectors _) := by
    refine Submodule.span_le.2 (Set.singleton_subset_iff.2 fun x hx => ?_)
    obtain ⟨n, hn⟩ := hx j
    rw [single_mulVec_eq, one_mul, hn, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (single_mem_integerVectors i)
  have spans : Submodule.span ℤ {X | X ∈ E :: z} =
      Submodule.span ℤ {E} ⊔ (2 : ℤ) • Pair.nn (integerVectors _) (integerVectors _) := by
    rw [← hz, ← Submodule.span_union]
    exact congrArg _ (Set.ext fun _ => List.mem_cons)
  refine ⟨E :: z, ?_⟩
  simp only [spans]
  refine ⟨right_lt_sup.2 fun le => ?_, sup_le unit (two_smul_le _), ?_⟩
  · obtain ⟨X, hX, twice⟩ := le (Submodule.mem_span_singleton_self E)
    obtain ⟨n, hn⟩ := hX _ (single_mem_integerVectors j) i
    have entry : (2 : ℚ) * n = 1 := by simpa [E, ← hn] using congrFun₂ twice i j
    have odd : 2 * n = 1 := mod_cast entry
    omega
  · rw [Submodule.sup_mul, Submodule.mul_sup, Submodule.span_mul_span, Set.singleton_mul_singleton,
      single_mul_single_of_ne _ _ _ _ (by simp [i, j]), Submodule.span_zero_singleton, bot_sup_eq]
    exact sup_le (mul_two_le unit) (two_mul_le (sup_le unit (two_smul_le _)))

/-- Theorem 31.4: `N = L = ℤ^m` without operators is an input, with `𝔮 = 2𝔯`, `f = 1`, and for `m ≥ 2` with a group `𝔮`
for which `f = 2` is the least choice. -/
theorem exists_isNil (hm : 1 ≤ m) {f : ℕ} (hf : f = 1 ∨ f = 2 ∧ 2 ≤ m) : ∃ x : GroupData, x.r = m ∧ x.Valid 1 1 ∧
    x.Ω = [] ∧ Pair.IsNil x.query.ring x.query.q f ∧ ∀ f' < f, ¬Pair.IsNil x.query.ring x.query.q f' := by
  obtain ⟨x, rfl, valid, same, -⟩ := exists_frameData hm le_rfl le_rfl
  have ring z : (GroupData.query ⟨x, [], z⟩).ring = Pair.nn (integerVectors _) (integerVectors _) :=
    (Pair.rr_nil (L := integerVectors _) (N := x.query.N)).trans (congrArg (Pair.nn _) same)
  obtain rfl | ⟨rfl, two⟩ := hf
  · obtain ⟨z, hz⟩ := exists_matrices (m := x.r)
    refine ⟨⟨x, [], z⟩, rfl, valid, rfl, ?_, fun f' lt h => h.one_le.not_gt lt⟩
    rw [ring, show (GroupData.query ⟨x, [], z⟩).q = _ from hz]
    exact ⟨two_smul_le _, le_rfl, two_mul_le (two_smul_le _), le_rfl, (pow_one _).le⟩
  · obtain ⟨z, larger, le, square⟩ := exists_larger two
    refine ⟨⟨x, [], z⟩, rfl, valid, rfl, ?_, fun f' lt h => ?_⟩ <;> rw [ring] at *
    · exact ⟨le, larger.le, square.trans larger.le, one_le_two, (sq _).trans_le square⟩
    · obtain rfl : f' = 1 := by have := h.one_le; omega
      exact larger.not_ge ((pow_one _).ge.trans h.pow_le)

/-- Theorem 39.6: `ℤ^m` without operators, with the standard basis of `ℤ^(8m) ⊆ Λ^♮`, is an input: with the chain
`𝔮₀ = 2𝔯`, and for `m ≥ 2` with a chain `𝔮₀ ⊋ 𝔮₁ = 2𝔯`. -/
theorem exists_anyData (hm : 1 ≤ m) {j₀ : ℕ} (hj : j₀ = 0 ∨ j₀ = 1 ∧ 2 ≤ m) :
    ∃ x : AnyData, x.m = m ∧ x.gens.length = j₀ + 1 ∧ x.Ω = [] ∧ let q := x.query
    Matrix.PosDef x.G ∧ (Pair.IsChain (Pair.rr q.Λ q.Λ (Pair.endStr q.Ω)) (q.chain.getD · ⊥) j₀ ∧ q.chain.Nodup) ∧
      Eight.IsRoot (Eight.discr q.S q.Λ) q.Q ∧
      Pair.IsFrame (Eight.eight q.S) (Eight.hull q.S q.Λ q.Λ q.Q) q.v ((96 * x.m) ^ 2) := by
  have form : Matrix.PosDef (1 : Matrix (Fin m) (Fin m) ℤ) := isForm_scalar one_pos
  obtain ⟨gens, length, chain⟩ : ∃ gens : List (List (Matrix (Fin m) (Fin m) ℚ)), gens.length = j₀ + 1 ∧
      let c := gens.map fun z => Submodule.span ℤ {X | X ∈ z}
      Pair.IsChain (Pair.rr ℤ^m (integerVectors _) []) (c.getD · ⊥) j₀ ∧ c.Nodup := by
    obtain ⟨z, hz⟩ := exists_matrices (m := m)
    rw [Pair.rr_nil]
    obtain rfl | ⟨rfl, two⟩ := hj
    · refine ⟨[z], rfl, ?_⟩
      simp only [List.map, hz]
      refine ⟨⟨two_smul_le _, nofun, rfl, fun j hj => ?_, nofun⟩, List.nodup_singleton _⟩
      obtain rfl := Nat.le_zero.1 hj
      exact sup_le (two_mul_le (two_smul_le _)) (two_mul_le (two_smul_le _))
    · obtain ⟨y, larger, le, square⟩ := exists_larger two
      refine ⟨[y, z], rfl, ?_⟩
      simp only [List.map, hz]
      refine ⟨⟨le, fun j hj => ?_, rfl, fun j hj => ?_, fun j hj => ?_⟩, by simp [larger.ne']⟩
      · obtain rfl := Nat.lt_one_iff.1 hj
        exact larger.le
      · obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 hj
        exacts [(sup_idem _).trans_le (square.trans larger.le), sup_le (mul_two_le le) (two_mul_le le)]
      · obtain rfl := Nat.lt_one_iff.1 hj
        exact square
  obtain ⟨Q, root⟩ :=
    Eight.exists_isRoot (Nat.cast_ne_zero.2 (Eight.discr_pos (N := integerVectors _) form.map_intCast).ne')
  let e := Fintype.equivFinOfCardEq (Enumeration.card_eq (Eight.Oct × Fin m)).symm
  let v : Eight.Frame (Fin m) := fun i => Pi.single (e.symm i) 1
  refine ⟨⟨m, 1, [], gens, Q, v, 1 / 2⟩, rfl, length, rfl, form, chain, root, (Enumeration.card_eq _).symm,
    fun i => Submodule.mem_sup_left fun a j => single_mem_integerVectors _ (a, j),
    (Pi.linearIndependent_single_one ..).comp _ e.symm.injective, fun i => ?_⟩
  have short := Pair.quad_gs_le (Eight.posDef_eight form.map_intCast) v i
  have norm (p) : quad (Eight.eight (ratM (1 : Matrix (Fin m) (Fin m) ℤ))) (Pi.single p 1) = 1 := by
    simp [quad_apply, Eight.eight, Matrix.map_one]
  rw [norm] at short
  have : (1 : ℝ) ≤ m := mod_cast hm
  exact (Rat.cast_le.2 short).trans (by push_cast; nlinarith)

/-! ## Orders and flags -/

/-- The lattice `A^u` in coordinates. -/
private theorem exists_standard {A : Type} [CommRing A] {bar : A ≃+* A} {n : ℕ} (order : Eight.IsCMOrder n bar)
    (b : Basis (Fin n) ℤ A) (u : ℕ) : ∃ (G : Matrix (Fin (u * n)) (Fin (u * n)) ℤ) (ρ : A →+* Matrix _ _ ℤ),
      Matrix.PosDef G ∧ (∀ a, (ρ a)ᵀ * G = G * ρ (bar a)) ∧ ∃ φ : _ → Fin u → A, IsStandardIsometry bar G ρ φ := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  let e : Basis (Fin (u * n)) ℤ (Fin u → A) :=
    (Pi.basis fun _ => b).reindex ((Equiv.sigmaEquivProd ..).trans finProdFinEquiv)
  let B : LinearMap.BilinForm ℤ (Fin u → A) := LinearMap.mk₂ ℤ (fun x y => ∑ i, Algebra.trace ℤ A (x i * bar (y i)))
    (by simp [add_mul, Finset.sum_add_distrib]) (by simp [Finset.mul_sum, -zsmul_eq_mul])
    (by simp [mul_add, Finset.sum_add_distrib]) (by simp [Finset.mul_sum, -zsmul_eq_mul])
  let ρ : A →+* Matrix _ _ ℤ :=
    (LinearMap.toMatrixAlgEquiv e).toRingEquiv.toRingHom.comp (Algebra.lsmul (A := A) ℤ ℤ (Fin u → A)).toRingHom
  have value := LinearMap.BilinForm.dotProduct_toMatrix_mulVec e B
  have action (a x) : e.equivFun.symm (ρ a *ᵥ x) = a • e.equivFun.symm x := by
    obtain ⟨y, rfl⟩ := e.equivFun.surjective x
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_apply]
    exact LinearMap.toMatrix_mulVec_repr e e _ y
  have apply (x y) : B x y = ∑ i, Algebra.trace ℤ A (x i * bar (y i)) := rfl
  have blocks : ratM (B.toMatrix e) =
      (Eight.copies u _ (Eight.traceForm bar b)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    ext p q
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective q
    obtain rfl | ne := eq_or_ne i j <;>
      simp [e, Eight.copies, Eight.traceForm, Pi.single_apply, apply_ite, @eq_comm _ _ i, *]
  have form : Matrix.PosDef (B.toMatrix e) := posDef_map_intCast_iff.1 <|
    blocks.symm.subst (motive := PosDef) (((order.standard b).copies u).posDef.submatrix (Equiv.injective _))
  refine ⟨B.toMatrix e, ρ, form, fun a => toBilin'.injective (LinearMap.ext₂ fun x y => ?_),
    e.equivFun.symm, e.equivFun.symm.bijective, map_add _, action, fun x y => (value x y).symm⟩
  rw [toBilin'_apply', toBilin'_apply', ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose,
    value, value, action, action]
  simp only [apply, Pi.smul_apply, smul_eq_mul, map_mul, order.bar_bar, mul_assoc, mul_left_comm]

/-- Corollary 39.8: for every connected CM-order `A` with a basis, such as `ℤ[ζ]` (`isCMOrder_cyclotomic`), and every
`u` the lattice `A^u` is an input. -/
theorem exists_cmQuery {A : Type} [CommRing A] {bar : A ≃+* A} {n : ℕ} (order : Eight.IsCMOrder n bar)
    (connected : Eight.IsConnected A) (b : Basis (Fin n) ℤ A) (u : ℕ) :
    ∃ table conj G mul, ∃ ρ : A →+* Matrix (Fin (u * n)) (Fin (u * n)) ℤ,
      let q : Eight.CMQuery := ⟨⟨n, table, conj, u * n, G, mul⟩, 1 / 2⟩
      q.u = u ∧ q.Gives bar b (ratHom ρ) ∧
        (∃ φ : _ → Fin u → A, IsStandardIsometry bar q.G ρ φ) ∧ SmallEps q.ε := by
  obtain ⟨G, ρ, form, adjoint, standard⟩ := exists_standard order b u
  have : Nontrivial A := ⟨_, _, connected.ne⟩
  refine ⟨fun k => Algebra.leftMulMatrix b (b k), of fun i k => b.repr (bar (b k)) i, G, fun k => ρ (b k), ρ,
    Nat.mul_div_cancel _ (Fin.pos_iff_nonempty.2 b.index_nonempty), ⟨order, fun _ => rfl,
      fun k => (b.sum_repr _).symm, fun _ => rfl, form.map_intCast, inferInstance, Pair.std_le_sharp,
      fun a _ => Pair.map_mulVec_mem_std (ρ a), fun a y z => ?_⟩, standard, isEps_half⟩
  have cast : (ratM (ρ a))ᵀ * ratM G = ratM G * ratM (ρ (bar a)) :=
    (Matrix.map_mul ..).symm.trans ((congrArg ratM (adjoint a)).trans (Matrix.map_mul ..))
  change (ratM G).bilin (ratM (ρ a) *ᵥ y) z = (ratM G).bilin y (ratM (ρ (bar a)) *ᵥ z)
  rw [bilin_apply, bilin_apply, mulVec_mulVec, ← cast, ← mulVec_mulVec, dotProduct_mulVec y, vecMul_transpose]

/-- After Corollary 39.8: for every CM-order `A` with a basis the standard `A`-lattice is an input. -/
theorem gives_standard {A : Type} [CommRing A] {bar : A ≃+* A} {n : ℕ} (hA : Eight.IsCMOrder n bar)
    (b : Basis (Fin n) ℤ A) :
    let table k := Algebra.leftMulMatrix b (b k)
    Eight.CMData.Gives ⟨n, table, of fun l k => b.repr (bar (b k)) l, n,
      of fun i j => Algebra.trace ℤ A (b i * bar (b j)), table⟩ bar b
      ((Int.castRingHom ℚ).mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom) :=
  ⟨hA, fun _ => rfl, fun k => (b.sum_repr (bar (b k))).symm, fun _ => rfl, hA.standard b⟩

/-- Theorem 31.5: `ℤ[ζ]^u` is an input, and `ζ` acts as an isometry. -/
theorem exists_root (u a : ℕ) : ∃ G Z : Matrix (Fin (u * 2 ^ a)) (Fin (u * 2 ^ a)) ℤ,
    Matrix.PosDef G ∧ Z ^ 2 ^ a = -1 ∧ Zᵀ * G * Z = G := by
  obtain ⟨G, ρ, form, adjoint, -⟩ :=
    exists_standard (isCMOrder_cyclotomic (bar := cyclotomicBar (2 ^ a)) fun _ => rfl).1 (Negacyclic.basis ℤ (2 ^ a)) u
  refine ⟨G, ρ (zeta ℤ _), form, by rw [← map_pow, zeta_pow_card, map_neg, map_one], ?_⟩
  rw [adjoint, Matrix.mul_assoc, ← map_mul]
  exact (congrArg (G * ρ ·) Negacyclic.conjugate_zeta_mul).trans (by simp)

/-- Theorem 40.3: `ℤ[ζ]^u` with `π = 1 - ζ` and a complete flag is an input, for (a) with the same flag on the other
side and for (c) with the identity. -/
theorem exists_piData {u : ℕ} (hu : 1 ≤ u) (a : ℕ) : ∃ x : PiData, let q := x.query
    x.m = u * 2 ^ a ∧ q.Valid ∧ q.u = u ∧ Exchange.IsFlag q.Λ' q.π' (flagOfBases x.V) ∧
      ∃ θ : Exchange.Layer q.Λ (Pair.act q.π q.Λ) ≃+ Exchange.Layer q.Λ' (Pair.act q.π' q.Λ'),
        Exchange.Induces (1 : Matrix (Fin x.m) (Fin x.m) ℚ) θ := by
  obtain ⟨G, Z, form, root, -⟩ := exists_root u a
  have isPi := Exchange.isPi_one_sub form root
  have corank := Exchange.corank_one_sub rfl root
  obtain ⟨l, flag⟩ : ∃ l, Exchange.IsFlag _ _ l := ⟨_, Exchange.isFlag_flagOf isPi 0⟩
  have rank : finrank ℤ (Fin (u * 2 ^ a) → ℤ) = u * 2 ^ a := by simp
  choose P hP using fun i : Fin (u + 1) => Pair.exists_ratL_eq (flag.seq.le (i.is_le.trans corank.ge))
  choose V hV using fun i => exists_generators rank (P i)
  have cast : ratM (1 - Z) = 1 - ratM Z := by simp [ratM, Matrix.map_sub, Matrix.map_one]
  have listed : flagOfBases (List.ofFn fun i => of (V i)) = l := by
    refine List.map_ofFn.trans (List.ext_getElem (by simp [flag.length, corank]) fun i _ hi => ?_)
    rw [List.getElem_ofFn]
    exact (congrArg Pair.ratL (hV _)).trans ((hP _).trans (List.getD_eq_getElem _ _ hi))
  refine ⟨⟨_, 2 ^ a, G, G, 1 - Z, 1 - Z, List.ofFn fun i => of (V i), 1 / 2⟩, ?_⟩
  simp only [PiData.query, Exchange.PiQuery.u, cast, listed]
  exact ⟨trivial, ⟨Nat.mul_pos hu (by positivity), isPi, isPi, rfl, Nat.le_mul_of_pos_left _ hu, flag, isEps_half⟩,
    corank, flag, .refl _, fun z => ⟨(one_mulVec z.1).symm ▸ z.2, by simp; rfl⟩⟩

end QL.Consistency
