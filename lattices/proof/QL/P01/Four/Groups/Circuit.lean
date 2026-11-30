/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Echelon.Reduced
import QL.P01.Four.Groups.Theorems
public import QLStatement.P01.Text.Five.Second
public import QL.P01.Four.Groups.Core
import QL.P01.Pair.Prepare.Plain
import QL.Data.ZModule.Size
import QL.Quantum.Staged.Long.CTrial
import QL.Quantum.Staged.Long.Held
import QL.P01.Adjoint.Poly.Params
public import QL.P01.Adjoint.Decomposition.Staged
public import QL.P01.Four.Stage.Apx
import QL.P01.Adjoint.Chains.Params

/-! # Generators of `O(L; 2𝔯)` (Theorem 37.14); the decomposition circuit over this circuit -/

public section

/-! ## The basis of Definition 37.1 is computed in polynomial time -/

namespace QL.Poly

open Four Pair Submodule
open scoped Pointwise

section
variable {A : Type} [Ring A] {n : ℕ} (y : Fin n → A)

/-- The coordinates modulo `2` of the products `y_s y_t`. -/
private noncomputable def table (s t : Fin n) : F2.V n := fun k => QL.intSolve y (y s * y t) k

/-- The entries `c s t k` and `c t s k` of a table, as functions of `s`. -/
private def equations (c : Fin n → Fin n → F2.V n) : List (F2.V n) :=
  (List.ofFn fun t => List.ofFn fun k s => c s t k).flatten ++ (List.ofFn fun t => List.ofFn fun k s => c t s k).flatten

/-- The element whose coordinates are the bits `z`. -/
private def lift (z : F2.V n) : A := QL.latticePoint y fun s => (z s).val

variable {y} (ind : Function.Injective (QL.latticePoint y))
include ind

private theorem latPoint_mem_two {a : Fin n → ℤ} :
    QL.latticePoint y a ∈ (2 : ℤ) • span ℤ (Set.range y) ↔ ∀ k, (a k : ZMod 2) = 0 := by
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun ⟨X, hX, e⟩ k => ?_, fun even => ?_⟩
  · obtain ⟨c, rfl⟩ := mem_span_iff_latticePoint.1 hX
    exact ⟨c k, (congrFun (ind ((map_smul ..).trans e)) k).symm⟩
  · choose c hc using even
    exact ⟨QL.latticePoint y c, mem_span_iff_latticePoint.2 ⟨c, rfl⟩,
      (map_smul ..).symm.trans (congrArg _ (funext fun k => (hc k).symm))⟩

variable (ring : span ℤ (Set.range y) * span ℤ (Set.range y) ≤ span ℤ (Set.range y))
include ring

/-- An element lies in `𝔠̃` if and only if its coordinates modulo `2` solve the equations. -/
private theorem latPoint_mem_ctilde {a : Fin n → ℤ} :
    QL.latticePoint y a ∈ ctilde (span ℤ (Set.range y)) ↔ ∀ u ∈ equations (table y), u ⬝ᵥ
      (fun s => (a s : ZMod 2)) = 0 := by
  have product s t := latticePoint_intSolve (ring (mul_mem_mul (subset_span ⟨s, rfl⟩) (subset_span ⟨t, rfl⟩)))
  have right t : QL.latticePoint y a * y t = QL.latticePoint y (∑ s, a s • QL.intSolve y (y s * y t)) := by
    simp only [map_sum, map_smul, product]
    simp only [latticePoint_apply, Finset.sum_mul, smul_mul_assoc]
  have left t : y t * QL.latticePoint y a = QL.latticePoint y (∑ s, a s • QL.intSolve y (y t * y s)) := by
    simp only [map_sum, map_smul, product]
    simp only [latticePoint_apply, Finset.mul_sum, mul_smul_comm]
  have generators : QL.latticePoint y a ∈ ctilde (span ℤ (Set.range y)) ↔ ∀ t,
      QL.latticePoint y a * y t ∈ (2 : ℤ) • span ℤ (Set.range y) ∧ y t * QL.latticePoint y a ∈ (2 : ℤ) • span ℤ
        (Set.range y) :=
    ⟨fun h t => h.2 _ (subset_span ⟨t, rfl⟩), fun h => ⟨mem_span_iff_latticePoint.2 ⟨a, rfl⟩,
      (span_le (p := comap (.mulLeft ℤ _) ((2 : ℤ) • span ℤ (Set.range y)) ⊓
        comap (.mulRight ℤ _) ((2 : ℤ) • span ℤ (Set.range y)))).2 (Set.range_subset_iff.2 h)⟩⟩
  simp only [generators, right, left, latPoint_mem_two ind, equations, List.forall_mem_append, List.forall_mem_flatten,
    List.forall_mem_ofFn_iff, forall_and]
  simp [table, _root_.dotProduct, mul_comm]

/-- `𝔠̃` is spanned by the lifts of a basis of the space of solutions and by the `2 y_t`. -/
private theorem ctilde_span : ctilde (span ℤ (Set.range y)) =
    span ℤ {X | X ∈ (perpBasis n (equations (table y))).map (lift y) ++ List.ofFn fun t => (2 : ℤ) • y t} := by
  set S := span ℤ {X | X ∈ (perpBasis n (equations (table y))).map (lift y) ++ List.ofFn fun t => (2 : ℤ) • y t}
  have doubles : (2 : ℤ) • span ℤ (Set.range y) ≤ S := by
    rw [Submodule.smul_span]
    refine span_mono ?_
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact List.mem_append_right _ (List.mem_ofFn.2 ⟨t, rfl⟩)
  have lifts (z) (hz : z ∈ span (ZMod 2) {b | b ∈ perpBasis n (equations (table y))}) :
      ∀ a : Fin n → ℤ, (fun s => (a s : ZMod 2)) = z → QL.latticePoint y a ∈ S := by
    induction hz using span_induction with
    | mem z hz =>
      intro a e
      have even : QL.latticePoint y (a - fun s => ((z s).val : ℤ)) ∈ S :=
        doubles ((latPoint_mem_two ind).2 fun k => by simp [← e])
      simpa [lift] using add_mem even (subset_span (List.mem_append_left _ (List.mem_map_of_mem hz)))
    | zero => exact fun a e => doubles ((latPoint_mem_two ind).2 (congrFun e))
    | add z z' _ _ ih ih' =>
      intro a e
      simpa using add_mem (ih (fun s => (z s).val) (by simp)) (ih' (a - fun s => ((z s).val : ℤ)) (by
        ext s
        simp [congrFun e s]))
    | smul c z _ ih =>
      obtain rfl | rfl : c = 0 ∨ c = 1 := by revert c; decide
      · exact fun a e => doubles ((latPoint_mem_two ind).2 fun k => by simpa using congrFun e k)
      · simpa using ih
  refine le_antisymm (fun X hX => ?_) (span_le.2 fun X hX => ?_)
  · obtain ⟨a, rfl⟩ := mem_span_iff_latticePoint.1 hX.1
    exact lifts _ ((span_perpBasis _).ge (mem_perp_span.2 ((latPoint_mem_ctilde ind ring).1 hX))) a rfl
  · obtain lifted | double := List.mem_append.1 hX
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 lifted
      exact (latPoint_mem_ctilde ind ring).2 (by simpa using mem_perp_span.1 ((span_perpBasis _).le (subset_span hz)))
    · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 double
      exact two_smul_le_ctilde ring ⟨_, subset_span ⟨t, rfl⟩, rfl⟩

end

variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)]
  [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] {r : ∀ i, Submodule ℤ (Matrix (ι i) (ι i) ℚ)} {D : Γ.ι → ℕ}
  (h0 : Poly Γ fun i => (0 : Matrix (ι i) (ι i) ℚ))
include h0

/-- After Definition 37.1: the group `𝔠̃`, by linear algebra modulo `2`. The zero matrix `h0` follows from `hr`
(`zsub_zero`); it names the format apart from the size of `𝔯`. -/
theorem ctilde (hr : Poly Γ r) (h : ∀ i, (r i).FG) (ring : ∀ i, r i * r i ≤ r i) : Poly Γ fun i => ctilde (r i) := by
  have hι := h0.enum_of_matrix
  have hy := hr.zBasis
  have indices := hr.enum_zrank h0
  have rank := indices.un
  have card := hι.card_bd
  have height i := coordHt_leafCount (V := fun i => Matrix (ι i) (ι i) ℚ) (h i)
  have products i s t : CoordHt (3 * QL.leafCount (r i) + Fintype.card (ι i))
      (Set.range (QL.zBasis (r i)) ∪ {QL.zBasis (r i) s * QL.zBasis (r i) t}) := by
    have entries := coordHt_matrix.1 (height i)
    refine HtOn.of_le ((height i).union (coordHt_matrix.2
      ((entries.dot entries (Fintype.card (ι i)).lt_two_pow_self.le).mono ?_))) (by omega)
    rintro _ ⟨_, rfl, j, k, rfl⟩
    exact ⟨_, _, fun _ => ⟨_, ⟨s, rfl⟩, _, _, rfl⟩, fun _ => ⟨_, ⟨t, rfl⟩, _, _, rfl⟩, rfl⟩
  have coordinates : Poly Γ fun i => table (QL.zBasis (r i)) :=
    lam indices (lam indices.weaken ((intSolve_of_union h0.weaken⁺ (.qdim h0.weaken⁺) rank.weaken⁺ hy.weaken⁺
      (matrix_mul (const 1) hι.weaken⁺ (hy.weaken.weaken.app var.weaken) (hy.weaken.weaken.app var)) (by poly)
      fun p => products _ _ _).fun_map (φ := fun _ => Int.cast) ((const 2).zmod_intCast var)))
  replace coordinates := coordinates.resize_small (.finPi rank.bd (.finPi rank.bd (.bits rank.bd))) fun _ _ _ => trivial
  have solutions := Poly.perpBasis_list rank (by poly [equations] : Poly Γ fun i => equations (table (QL.zBasis (r i))))
  have lifts : Poly Γ fun i => (perpBasis _ (equations (table (QL.zBasis (r i))))).map (lift (QL.zBasis (r i))) :=
    solutions.list_map (latPoint_fin h0.weaken hy.weaken (by poly))
  have doubles : Poly Γ fun i => List.ofFn fun t => (2 : ℤ) • QL.zBasis (r i) t :=
    (hy.fun_map (φ := fun _ Y => (2 : ℤ) • Y)
      (var.matrix_smul (((const 2).rat_mul var).congr fun _ => by simp))).ofFn_fun
  have count := (rank.bd.add rank.bd).of_le fun i => List.length_append.trans_le (Nat.add_le_add
    ((List.length_map (lift (QL.zBasis (r i)))).trans_le ((isReducedList_perpBasis
      (equations (table (QL.zBasis (r i))))).length_le.trans_eq (Fintype.card_fin _)))
    (List.length_ofFn (f := fun t => (2 : ℤ) • QL.zBasis (r i) t)).le)
  refine (zspan_list_of_ht h0 (.qdim h0) (lifts.list_append doubles) count (by poly)
    fun i => ((height i).combinations (b := 1)).mono fun X hX => ?_).congr fun i => ?_
  · obtain lifted | double := List.mem_append.1 hX
    · obtain ⟨z, -, rfl⟩ := List.mem_map.1 lifted
      exact ⟨_, fun t => (Nat.abs_cast _).trans_le (mod_cast (z t).val_le), rfl⟩
    · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 double
      exact ⟨Pi.single t 2, fun s => by by_cases e : s = t <;> simp [e], by simp⟩
  · have basis := isBasis_zBasis (h i)
    have ind := (basis.indep.restrict_scalars' ℤ).fintypeLinearCombination_injective
    exact (ctilde_span ind (basis.spannedLattice_eq.symm ▸ ring i :)).symm.trans
      (congrArg Four.ctilde basis.spannedLattice_eq)

omit h0 in
/-- After Definition 37.1: the Smith normal form for `𝔠̃ ⊆ 𝔯`. -/
private theorem smithOf_ctilde (hD : PolyU Γ D) (hr : Poly Γ r) (h : ∀ i, Adaptable (D i) (r i) (Four.ctilde (r i)))
    (hc : Poly Γ fun i => Four.ctilde (r i)) : Poly Γ fun i => Pair.smithOf (D i) (r i) (Four.ctilde (r i)) :=
  smithOf hD hr hc h (PBd.of_le (by poly) fun _ => min_le_right ..)

end QL.Poly

/-! ## The circuits -/

namespace QL.Pair

open Adjoint Four
open scoped Pointwise

namespace GenQuery

variable {r k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] (q : GenQuery r ι)

/-- The elements `x_t` of a basis as in Definition 37.1, with `μ_b = 2 k r`. -/
@[expose] noncomputable def coreC (k : ℕ) : Fin (q.D - 2 * k * r) → Matrix ι ι ℚ := Four.coreC _ (2 * k * r) q.ring

/-- The elements `x'_t` of this basis. -/
@[expose] noncomputable def coreB (k : ℕ) : Fin (2 * k * r) → Matrix ι ι ℚ := Four.coreB (q.D - 2 * k * r) _ q.ring

variable {q}

omit [Enumeration ι] in
theorem ValidSplit.term_zero (h : q.ValidSplit) : q.term 0 = (2 : ℤ) • q.ring := by
  simpa [h.zero] using h.chain.last

theorem ValidTwo.rows (h : q.ValidTwo k) (hD : 2 * k * r < q.D) :
    Rows q.S q.L q.N (endStr q.Ω) (kap q.Rsq) (q.coreC k) (q.coreB k) :=
  ⟨h.pair, h.single, isCore_coreBasis h.pair.fg_rr (rr_mul_rr h.pair.le)
    (Nat.mul_pos (Nat.mul_pos two_pos h.one_le) h.params.one_le_r) (by omega) (h.rank.trans (by omega)) h.border,
    seven_le_kap⟩

omit [Enumeration ι] in
theorem ValidTwo.adaptable (h : q.ValidTwo k) (large : 2 * k * r < q.D) :
    Adaptable (q.D - 2 * k * r + 2 * k * r) q.ring (ctilde q.ring) :=
  ⟨h.pair.fg_rr, h.rank.trans (Nat.sub_add_cancel large.le).symm, fun _ hX => (mem_ctilde.1 hX).1,
    two_smul_le_ctilde (rr_mul_rr h.pair.le)⟩

variable [Enc ι] [Sixteenth]

/-- The circuit of Theorem 37.13 for `Γ(2𝔯)`, and part 2. -/
private noncomputable def ValidTwo.afterBasis (h : q.ValidTwo k) (large : 2 * k * r < q.D) (β : ℕ) :
    Trial (List (Matrix ι ι ℚ)) :=
  let x := Fin.append (q.coreC k) (q.coreB k)
  (Four.stabilizer (Sixteenth.gate (gateBits (q.D - 2 * k * r) (2 * k * r) (dd r q.Rsq) (kap q.Rsq)))
    (.of (h.rows large).code)
    (fun a : Fin (q.D - 2 * k * r + 2 * k * r) → ℕ => coordBits (kap q.Rsq) (fun _ => 2) _ fun t => a t) (dd r q.Rsq)
    (kap q.Rsq) (q.action β q.bases x (fun _ => 2) _) (q.prep β q.toInput)).bind
      (q.readOut q.bases.2 x fun _ => 2)

/-- The second circuit records a basis of `𝔠̃`, the Smith normal form and the basis of `𝔯`; `afterBasis` follows. -/
private theorem ValidTwo.secondTrial_eq (h : q.ValidTwo k) (large : 2 * k * r < q.D) (β : ℕ) :
    let D := q.D - 2 * k * r + 2 * k * r
    ∃ fromRing fromCore fromForm fromBasis, q.secondTrial β k = q.withBases fromRing ∧
      fromRing q q.bases q.ring = .knowing (hermiteBasis (ctilde q.ring)) fromCore ∧
      fromCore (hermiteBasis (ctilde q.ring)) = .knowing (smithOf D q.ring (ctilde q.ring)) fromForm ∧
      fromForm (smithOf D q.ring (ctilde q.ring)) = .knowing (coreBasis D q.ring) fromBasis ∧
      fromBasis (coreBasis D q.ring) = h.afterBasis large β := by
  have same : coreBasis _ q.ring = Fin.append (q.coreC k) (q.coreB k) := Fin.append_castAdd_natAdd.symm
  have spanned : spannedBy (hermiteBasis (ctilde q.ring)) = ctilde q.ring :=
    span_ofFn_zgen (h.pair.fg_rr.of_le (h.adaptable large).le)
  unfold secondTrial
  refine ⟨_, _, _, _, rfl, rfl, by rw [spanned], rfl, ?_⟩
  rw [same]
  simp only [(h.rows large).setup.strings_eq (h.rows large).adapted (h.rows large).len]
  rfl

/-- The second circuit applies `Prep` as often as that of Theorem 37.13, whatever the outcomes are. -/
theorem copies_secondTrial [Means] [Sines] [∀ r ν, (smithTask r ν).Method] {ε : ℝ}
    (gate : ∀ e, IsGate (Sixteenth.gate e) ε) (q : GenQuery r ι) (β k : ℕ) :
    let copies := prepCount₂ (q.D - 2 * k * r) (2 * k * r) (dd r q.Rsq) (kap q.Rsq)
    (q.secondTrial β k).circuit.Applies Stab.prepName copies copies := by
  unfold secondTrial
  exact applies_withBases fun _ _ _ _ _ =>
    Trial.applies_knowing fun _ => Trial.applies_knowing fun _ => Trial.applies_knowing fun _ => Trial.applies_before
      (copies_stabilizer seven_le_kap (gate _) _ _ (count_prep ..) fun _ => count_action ..)
      fun _ => .never (GenQuery.count_readOut ..)

end GenQuery

/-- The probability of failure is less than `1/4`. -/
private theorem failure_lt {r D b : ℕ} {R₁sq Rsq : ℚ} (h : Params r D [] R₁sq Rsq) (le : b ≤ D) :
    1 / 16 + sz₂ (D - b) b (dd r Rsq) (kap Rsq) * (eps₁ r Rsq + 4 * 2 ^ (-(dd r Rsq : ℝ) / 2)) < (1 / 4 : ℝ) := by
  have failure := failure_le ((Nat.sub_add_cancel le).symm ▸ h : Params r (D - b + b) [] R₁sq Rsq)
  rw [delta] at failure
  linarith

section
variable [Extra]
  {Q : QCtx} {r β k : Q.par.ι → ℕ} {P : Q.par.ι → GenPar} {ι : Q.all.ι → Type} [∀ j, Fintype (ι j)]
  [∀ j, DecidableEq (ι j)] [∀ j, Enumeration (ι j)] [∀ j, Enc (ι j)] [∀ j, Enc.Injective (ι j)]
  {q : ∀ j, GenQuery (r (Q.π j)) (ι j)} (h : GenFamily β P q) (hk : PolyU Q.par k) (zero : ∀ i, (P i).μ = [])
  (le : ∀ i, 1 ≤ k i ∧ k i ≤ r i) (two : ∀ j, ((P (Q.π j)).on (q j)).ValidTwo (k (Q.π j)))
include h hk zero le two

variable [Sixteenth] [Sixteenth.Ok]

/-- `μ_𝔟 = 2 k r` -/
local notation "μ𝔟 " i:max => 2 * k i * r i
/-- `μ_𝔠 = D - μ_𝔟` -/
local notation "μ𝔠 " i:max => GenPar.D (P i) - 2 * k i * r i
/-- The query `j` with its parameters. -/
local notation "𝓆 " j:max => GenPar.on (P (Q.π j)) (q j)
/-- The basis `(x_t)`, `(x'_t)` of `𝔯`. -/
local notation "𝓍 " j:max =>
  Fin.append (GenQuery.coreC (𝓆 j) (k (Q.π j))) (GenQuery.coreB (𝓆 j) (k (Q.π j)))

private theorem afterBasis [Extra.Had] (large : ∀ i, μ𝔟 i < (P i).D) (bases : Poly Q.all fun j => (𝓆 j).bases)
    (basis : Poly Q.all fun j => coreBasis (μ𝔠 (Q.π j) + μ𝔟 (Q.π j)) (𝓆 j).ring) :
    (CTrial Q (fun i => sz₂ (μ𝔠 i) (μ𝔟 i) (dd (r i) (P i).Rsq) (kap (P i).Rsq)) (fun _ => 0)
      fun j => (two j).afterBasis (large _) (β (Q.π j))) ∧
    ∀ j, ∃ K, ((two j).afterBasis (large _) (β (Q.π j))).HasLaw K ∧ (𝓆 j).ReturnsFew K := by
  have hQ := h.fine.ok
  have hq := h.query
  have hr := h.rank
  have rows j : Rows (c := μ𝔠 (Q.π j)) (b := μ𝔟 (Q.π j)) (q j).S (q j).L (q j).N (endStr (q j).Ω) (kap (P (Q.π j)).Rsq)
      ((𝓆 j).coreC (k (Q.π j))) ((𝓆 j).coreB (k (Q.π j))) := (two j).rows (large _)
  have hb : PolyU Q.par fun i => μ𝔟 i := .of_le (by poly) (GenPar.polyU_D h.par) fun i => (large i).le
  have hc := (GenPar.polyU_D h.par).un_sub hb
  have hκ := kap.polyU (GenPar.poly_Rsq h.par)
  have hd := Adjoint.dd.polyU hr (GenPar.poly_Rsq h.par)
  have hD : PolyU Q.par fun i => μ𝔠 i + μ𝔟 i :=
    (GenPar.polyU_D h.par).congr fun i => congrArg _ (Nat.sub_add_cancel (large i).le).symm
  have ring := GenQuery.poly_ring hq h.valid
  have h0 := poly_zero_like (GenQuery.poly_S hq)
  have same j : 𝓍 j = coreBasis _ (𝓆 j).ring := Fin.append_castAdd_natAdd
  have low : Low Q.all fun j => flat (𝓍 j) :=
    ⟨_, by poly [adaptedHt], fun j => (Adaptable.ht_adaptedBasis (ι := ι) ((two j).adaptable (large _))).sub
      fun t p => ⟨t, p, congrFun₂ (congrArg flat (same j)) t p⟩⟩
  have both : Poly Q.all fun j => 𝓍 j := basis.congr fun j => (same j).symm
  have hx : Poly Q.all fun j => (𝓆 j).coreC (k (Q.π j)) :=
    .lam (.fin (hQ.poly hc)) (basis.weaken.app (Poly.fin_castAdd .var))
  have hx' : Poly Q.all fun j => (𝓆 j).coreB (k (Q.π j)) :=
    .lam (.fin (hQ.poly hb)) (basis.weaken.app (Poly.fin_natAdd (hQ.poly hc.toPoly).weaken .var))
  have hε : Poly Q.all fun j (_ : Fin (μ𝔠 (Q.π j) + μ𝔟 (Q.π j))) => 2 := .fun_const (.fin (hQ.poly hD)) (.const 2)
  have coded := coded_rows (c := fun i => μ𝔠 i) (b := fun i => μ𝔟 i) (κ := fun i => kap (P i).Rsq) rows hc hb hκ hx hx'
    low h0 hQ
  have source := h.source bases (𝔮 := fun j => (2 : ℤ) • rr (q j).L (q j).N (endStr (q j).Ω))
    (D := fun i => μ𝔠 i + μ𝔟 i) (n := fun i => kap (P i).Rsq * (μ𝔠 i + μ𝔟 i) - (μ𝔠 i + μ𝔟 i)) (x := fun j => 𝓍 j)
    (ε := fun _ _ => 2) (fun j => (rows j).setup) (fun j => (rows j).adapted) (fun j => (rows j).len)
    hD.bd both hε low coded
  rw [funext fun j => (rows j).setup.range_barHom] at source
  obtain ⟨-, partOne, output⟩ := sieve₂ (c := fun i => μ𝔠 i) (b := fun i => μ𝔟 i)
    (κ := fun i => kap (P i).Rsq) rows hc hb hd hκ coded h.fine
    (fun i => ⟨seven_le_kap, le_trans (by norm_num) (nine_le_dd (h.params i).one_le_r (h.params i).one_le_R)⟩)
    (fun i => ⟨Nat.sub_pos_of_lt (large i), Nat.mul_pos (Nat.mul_pos two_pos (le i).1) ((le i).1.trans (le i).2)⟩)
    source
  exact h.readOut bases (𝔮 := fun j => (2 : ℤ) • rr (q j).L (q j).N (endStr (q j).Ω))
    (D := fun i => μ𝔠 i + μ𝔟 i) (n := fun i => kap (P i).Rsq * (μ𝔠 i + μ𝔟 i) - (μ𝔠 i + μ𝔟 i)) (x := fun j => 𝓍 j)
    (ε := fun _ _ => 2) (fun j => (two j).term_zero.symm) (fun j => (rows j).setup) (fun j => (rows j).adapted)
    (fun j => (rows j).len) hD.bd both hε low partOne
    (fun j => (output j).2.imp fun _ found => ⟨found.1, by rw [(rows j).setup.range_barHom]; exact found.2⟩)
    (fun j => failure_lt (zero _ ▸ h.params (Q.π j)) (large _).le)
    fun j => by simp [muSum, Adjoint.len, gens, zero, Nat.sub_add_cancel (large _).le]

/-- Step 1 of the proof of Theorem 37.14, the second circuit. -/
private theorem second [Extra.Had] (large : ∀ i, μ𝔟 i < (P i).D) :
    (CTrial Q (fun i => sz₂ (μ𝔠 i) (μ𝔟 i) (dd (r i) (P i).Rsq) (kap (P i).Rsq)) (fun _ => 0)
      fun j => (𝓆 j).secondTrial (β (Q.π j)) (k (Q.π j))) ∧
    ∀ j, ∃ K, ((𝓆 j).secondTrial (β (Q.π j)) (k (Q.π j))).HasLaw K ∧ (𝓆 j).ReturnsFew K := by
  have hD : PolyU Q.par fun i => μ𝔠 i + μ𝔟 i :=
    (GenPar.polyU_D h.par).congr fun i => congrArg _ (Nat.sub_add_cancel (large i).le).symm
  have adaptable j := (two j).adaptable (large _)
  choose fromRing fromCore fromForm fromBasis start coreHeld formHeld basisHeld rest using
    fun j => (two j).secondTrial_eq (large _) (β (Q.π j))
  refine ⟨(h.withBases (R := fromRing) fun j known bases ring => ?_).congr fun j => (start j).symm, fun j => ?_⟩
  · have h0 := poly_zero_like (GenQuery.poly_S known.query)
    refine (CTrial.knowing_share known.fine (Poly.ctilde h0 ring (fun p => (adaptable _).fg)
      fun p => rr_mul_rr (two _).toValid.pair.le).zgen_list
      fun small core => ?_).congr fun p => (coreHeld _).symm
    have withCore := known.weaken small
    have smith := Poly.smithOf_ctilde (withCore.fine.ok.poly hD) ring.weaken (fun p => adaptable _)
      ((h0.weaken.mk core).of_enc fun _ => rfl)
    refine (CTrial.knowing_share withCore.fine smith fun small form => ?_).congr fun p => (formHeld _).symm
    have withForm := withCore.weaken small
    have adapted := Poly.adaptedBasis (withForm.fine.ok.poly hD) ring.weaken⁺ (fun p => adaptable _) form
    refine (CTrial.knowing_share withForm.fine adapted fun small basis => ?_).congr fun p => (basisHeld _).symm
    exact (afterBasis (withForm.weaken small) hk zero le (two <| j ·.1.1.1) large bases.weaken⁺ basis).1.congr
      fun p => (rest _).symm
  · have ring := GenQuery.poly_ring h.query h.valid
    have core := Poly.ctilde (poly_zero_like (GenQuery.poly_S h.query)) ring (adaptable · |>.fg)
      fun j => rr_mul_rr (two j).toValid.pair.le
    have basis := Poly.adaptedBasis (h.fine.ok.poly hD) ring adaptable
      (.smithOf_ctilde (h.fine.ok.poly hD) ring adaptable core)
    obtain ⟨K, law, returns⟩ := (afterBasis h hk zero le two large h.bases basis).2 j
    refine ⟨K, start j ▸ (h.valid j).hasLaw_withBases ?_, returns⟩
    rw [coreHeld]
    refine .knowing ?_
    rw [formHeld]
    refine .knowing ?_
    rw [basisHeld]
    exact .knowing (rest j ▸ law)

/-- Theorem 37.14 as later proofs use it, with `C₄ = 237`; `Pair.SecondCircuit` is read off it. The size is at most
`poly(β)` times the bound `szUsed` for the number of copies of the class state, which is at most `𝖲_k(r, R) poly(β)`;
the space is at most `poly(β)`. -/
theorem circuit₂ [Extra.Had] :
    (CTrial Q (fun i => szUsed (k i) (r i) (P i).D (P i).Rsq) (fun _ => 0)
      fun j => (𝓆 j).generators₂Trial (β (Q.π j)) (k (Q.π j))) ∧
    (∃ p, PBd Q.par p ∧ ∀ i, (szUsed (k i) (r i) (P i).D (P i).Rsq : ℝ) ≤ p i * szK (k i) (r i) (P i).Rsq) ∧
    ∀ j, ∃ K, ((𝓆 j).generators₂Trial (β (Q.π j)) (k (Q.π j))).HasLaw K ∧ (𝓆 j).ReturnsFew K := by
  let use i := UseSecond (k i) (r i) (P i).D (P i).Rsq
  have hr := h.rank
  have hP := h.par
  obtain ⟨first, returns⟩ := circuit h
  obtain ⟨second, returns₂⟩ := second (h.restrict use) hk.weaken (zero ·.1) (le ·.1) (two ·.1) fun p => p.2.2.1
  obtain ⟨C, size⟩ := exists_szUsed_le
  refine ⟨.cases (C := use) h.fine (by poly [use, UseSecond]) (.const 0) ?_ ?_,
    ⟨_, (PBd.const C).mul ((Adjoint.lam.polyU hr (GenPar.poly_Rsq hP)).un_pow 3).bd, fun i => ?_⟩, fun j => ?_⟩
  · exact (second.mono (fun p => (ite_eq_left p.2.2).ge) (.const 0) fun _ => le_rfl).congr
      fun p => (ite_eq_left p.2.2).symm
  · exact (first.weakenPar.mono (fun p => zero p.1 ▸ (ite_eq_right p.2.2).ge) (.const 0) fun _ => le_rfl).congr
      fun p => (ite_eq_right p.2.2).symm
  · rw [mul_comm]
    exact_mod_cast size (zero i ▸ h.params i) (le i).1 (le i).2
  · rw [GenQuery.generators₂Trial]
    split_ifs with used
    exacts [returns₂ ⟨j, (), used⟩, returns j]

/-- Corollary 36.5 for the circuit of Theorem 37.14. -/
theorem decomposition_circuit [Extra.Had] :
    (CTrial Q (fun i => szUsed (k i) (r i) (P i).D (P i).Rsq) (fun _ => 0)
      fun j => (𝓆 j).decompositionTrial (β (Q.π j)) (k (Q.π j))) ∧
    (∃ p, PBd Q.par p ∧ ∀ i, (szUsed (k i) (r i) (P i).D (P i).Rsq : ℝ) ≤ p i * szK (k i) (r i) (P i).Rsq) ∧
    ∀ j, ∃ K, ((𝓆 j).decompositionTrial (β (Q.π j)) (k (Q.π j))).HasLaw K ∧
      Splits (q j).S (q j).L (q j).N (endStr (q j).Ω) (K.map spans) := by
  obtain ⟨generators, size, returns⟩ := circuit₂ h hk zero le two
  have group j : (𝓆 j).group = OrthQ (q j).S (q j).L (endStr (q j).Ω) ((2 : ℤ) • rr (q j).L (q j).N (endStr (q j).Ω)) :=
    congrArg (OrthQ _ _ _) (two j).term_zero
  obtain ⟨uniform, splits⟩ := splitting_circuit generators h.un_muSum h.form h.L.leafCount h.basis
    (fun j => (two j).basis) (fun j => (two j).pair) (fun j => (two j).single)
    fun j => (returns j).imp fun _ hK => ⟨hK.1, group j ▸ hK.2.sound, group j ▸ hK.2.complete, hK.2.length⟩
  exact ⟨uniform, size, splits⟩

end

/-- The output of the decomposition circuit on one input. -/
theorem GenQuery.ValidTwo.splits [Extra] [Extra.Had] [Sixteenth] [Sixteenth.Ok] {r β k : ℕ} {q : GenQuery r (Fin r)}
    (h : q.ValidTwo k) (hβ : q.Bits β) :
    ∃ K, (q.decompositionTrial β k).HasLaw K ∧ Splits q.S q.L q.N (endStr q.Ω) (K.map Pair.spans) :=
  have alone : GenFamily (Q := .of ⟨Unit, fun _ => .nil, fun _ => 0⟩) (ι := fun _ => Fin r) (r := fun _ => r)
      (fun _ => β) (fun _ => q.par) fun _ => q :=
    ⟨.of (.const (UnaryNumber.mk 0)) (.const 1), .const (UnaryNumber.mk r), .const (UnaryNumber.mk β),
      .const _, fun _ => h.params, .const _, .const _, .const _, .const _, fun _ => h.toValid, fun _ => hβ⟩
  (decomposition_circuit alone (.const (UnaryNumber.mk k)) (fun _ => h.zero) (fun _ => ⟨h.one_le, h.le⟩) fun _ => h).2.2
    ()

theorem Splits.mem_laws {I : Ix} {r k : ℕ} {q : GenQuery r I.T} {K} (h : Splits q.S q.L q.N (endStr q.Ω) K) :
    K ∈ split2Task.laws (q.call I, k) := fun _ =>
  ⟨fun o ho => (h.ok o ho).1, (PMF.pr_compl _ {o | SplitAll q.S q.L q.N (endStr q.Ω) o}).trans_le (by
    have := h.all
    change _ ≤ ((1 / 4 : ℚ) : ℝ)
    push_cast
    linarith)⟩

end QL.Pair
