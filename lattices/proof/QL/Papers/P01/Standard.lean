/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.Five
public import QLStatement.P01.Side.Scaled
import QL.Papers.P01.Apply
import QL.Papers.P01.Gap
import QL.Papers.P01.Runs
import QL.Close.Short.FP
import QL.P01.Eight.Isometry.CM
import QL.P01.Conjectures.Decompose
import QL.P01.Conjectures.Gap
import QL.P01.Conjectures.Genus
import QL.P01.Conjectures.Main
import QL.Papers.P01.Hermite

/-! # Paper 1: Corollary 39.8, Section 31.4, and the sentences of the abstract on Barnes-Wall lattices and on the
conjectures, in the words of `PaperDefs` and `PaperDetails` -/

public section

namespace QL.P01

open Crypto Matrix Real Pair Filter

theorem corollary_39_8_of [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] [Lagrange.Program] [LS.Routines]
    {P : Prog Empty Empty} {C : ℕ} (h : Iso.StandardIsometries P C) : Corollary_39_8 := by
  obtain ⟨_, h⟩ := h
  refine ⟨P, C, fun u hu n m A _ _ _ b bar G ρ ε => ?_⟩
  intro IsStandard rank conj connected hG adjoint ⟨Φ, bijective, standard⟩ pos le κ
  obtain rfl : u = m / n := rank ▸ (Nat.mul_div_cancel u (Fin.pos_iff_nonempty.2 b.index_nonempty)).symm
  let q : Eight.CMQuery := ⟨⟨n, fun k => Algebra.leftMulMatrix b (b k), of fun l k => b.repr (bar (b k)) l, m, G,
    fun k => ρ (b k)⟩, ε⟩
  have lattice : Eight.IsALattice bar (ratM G) (integerVectors _) (Iso.ratHom ρ) := by
    refine ⟨hG, inferInstance, std_le_sharp, fun a y hy => map_mulVec_mem_std _ hy, fun a x y => ?_⟩
    have cast : (ratM (ρ a))ᵀ * ratM G = ratM G * ratM (ρ (bar a)) := by
      simpa only [ratM, Matrix.map_mul, transpose_map] using congrArg ratM (adjoint a)
    change bilin _ (ratM (ρ a) *ᵥ x) y = bilin _ x (ratM (ρ (bar a)) *ᵥ y)
    rw [bilin_apply, bilin_apply, mulVec_mulVec, ← cast, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have gives : q.Gives bar b (Iso.ratHom ρ) :=
    ⟨⟨inferInstance, ⟨b.equivFun.toAddEquiv⟩, conj⟩, fun _ => rfl, fun k => (b.sum_repr _).symm, fun _ => rfl, lattice⟩
  rw [← T_eq hu, ← T_eq le_rfl]
  exact returns_of_solves (h q hu A bar b ρ gives ⟨zero_ne_one, connected⟩ ⟨_, bijective, fun x y => by
      simp [funext_iff, mulVec_add, add_smul, Finset.sum_add_distrib, -zsmul_eq_mul], standard⟩ ⟨pos, le⟩) rfl
    (fun Y _ => ⟨Y, trivial, rfl⟩) (fun Y good => ⟨Y, ⟨good.1, good.2.2⟩, rfl⟩) κ

/-- The hypotheses of Corollary 39.8 are met by `A = ℤ` and the lattice `ℤ`. -/
example : ∃ φ : (Fin 1 → ℤ) → Fin 1 → ℤ, φ.Bijective ∧ (∀ a x, φ (algebraMap ℤ (Square 1) a *ᵥ x) = a • φ x) ∧
    ∀ x y, ∑ i, Algebra.trace ℤ ℤ (φ x i * RingEquiv.refl ℤ (φ y i)) = x ⬝ᵥ (1 : Square 1) *ᵥ y :=
  ⟨id, Function.bijective_id, fun a x => by simp, fun x y => by simp [dotProduct]⟩

private theorem isFamily_of {n Q} (h : Iso.IsFamily ⊥ n Q) : IsFamily n Q := by
  obtain ⟨a, short⟩ := h.short
  obtain ⟨a', gap⟩ := h.gap
  refine ⟨h.mono, fun i => ⟨h.posDef i, fun j k => ?_⟩, a + a' + 1, ?_⟩
  · simpa [eq_comm] using Subring.mem_bot.1 (h.mem i j k)
  filter_upwards [short, gap, h.mono.tendsto_atTop.eventually_ge_atTop 2] with i short gap two
  have more {e} (le : e ≤ a + a' + 1) : n i ^ e ≤ n i ^ (a + a' + 1) := Nat.pow_le_pow_right (by omega) le
  refine ⟨le_trans ?_ (more (e := a + 1) (by omega)),
    (gap_eq (by omega) (h.posDef i)).trans_le (gap.trans (mod_cast more (by omega)))⟩
  have := length_bitsOf (Q i)
  rw [pow_succ, bitSize]
  nlinarith

private theorem returns_of_within {α β : Type} [Enc α] [Enc β] {P κ t} {x : α} {good : β → Prop}
    (h : ∀ input, Gives κ input x → ∃ m, Within P [κ] input t t fun p : (BitVec m → Prop) → ℝ =>
      2 / 3 ≤ p fun r => ∃ y, good y ∧ Says r y) :
    Returns P κ x t t fun probability => 2 / 3 ≤ probability {y | good y} :=
  h

private theorem SolvesOnShort.mono {α β : Type} [Enc α] [Enc β] {P words t t'} {x : α} {good : β → Prop}
    (h : SolvesOnShort P words x t good) (le : t ≤ t') : SolvesOnShort P words x t' good := fun κ short input given =>
  have ⟨m, qubits, T, steps, rest⟩ := h κ short input given
  ⟨m, fun fuel r mem => (qubits fuel r mem).trans le, T, steps.trans le, rest⟩

private theorem searches_of {P n Q a f} (h : ∀ᶠ i in atTop, ∀ κ ≤ n i ^ a, Iso.Searches P κ (Q i) (2 ^ f (n i))) :
    Searches P n Q a f :=
  h.mono fun _ solves S same κ le => returns_of_within fun input => solves κ le S input same

private theorem distinguishes_of {P n Q a f}
    (h : ∀ᶠ i in atTop, ∀ κ ≤ n i ^ a, Iso.Distinguishes P κ (Q i) (2 ^ f (n i))) : Distinguishes P n Q a f :=
  h.mono fun _ solves b S same κ le =>
    returns_of_within fun input given => by simpa only [exists_eq_left] using solves κ le S input b same given

private theorem IsScaledBarnesWall.trusted {r} {Q : Square r ℚ} (h : IsScaledBarnesWall Q) : Iso.IsScaledBarnesWall Q :=
  have ⟨j, pos, rank, s, b, scale, which, independent, span, positive, entries⟩ := h
  ⟨j, of fun i k => b i ⬝ᵥ b k, scale, pos, rank, positive, Matrix.ext entries,
    s, b, 1, which, independent, Set.ext_iff.1 span, one_pos, fun _ _ => (one_mul _).symm⟩

private theorem sameInvariants_of {r} {S S' : Square r ℚ} (h : Iso.SameInvariants S S') : SameInvariants S S' :=
  ⟨h.det, h.gcd, h.parity, h.genus⟩

theorem statement_invariantsAreGenus : Statement_invariantsAreGenus := fun r S S' form form' =>
  ⟨(·.2.2.2), fun genus => sameInvariants_of ((Iso.invariantsAreGenus r S S' form form').2 genus)⟩

theorem abstract_conjecturesImplyBounds : Abstract_conjecturesImplyBounds := by
  refine ⟨fun n Q family ⟨f, linear, a, hard⟩ => ?_, fun n Q family conjecture genus => ?_⟩
  · obtain ⟨c, pos, le⟩ := Iso.IsLinear.exists_le linear family.1
    refine ⟨c, pos, a, fun P fast => hard P ?_⟩
    filter_upwards [fast, le] with i fast le S same using (fast S same).mono le
  · obtain ⟨f, linear, a, hard⟩ := conjecture fun i =>
      (statement_invariantsAreGenus _ _ _ ((family 0).2.1 i).1 ((family 1).2.1 i).1).2 (genus i)
    obtain ⟨c, pos, le⟩ := Iso.IsLinear.exists_le linear (family 0).1
    refine ⟨c, pos, a, fun P fast => hard P ?_⟩
    filter_upwards [fast, le] with i fast le b S same using (fast b S same).mono le

private theorem isLeastScale_iff {r} {G : Square r ℚ} {s} : IsLeastScale G s ↔ Sharp.IsLeastScale G s := by
  rw [IsLeastScale, toBilin'_eq_bilin]
  refine Eq.to_iff (congrArg (IsLeast · s) (Set.ext fun t => exists_congr fun P => ?_))
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩

theorem statement_leastScale : Statement_leastScale := by
  have input := Poly.given (x := fun x : Σ m, Square m ℚ × Blocks m => x.2)
  have scales := Sharp.poly_scales input.fst.un_dim input.fst input.snd
  refine ⟨⟨fun x => (((Iso.firstColumns x.2).map fun k => Iso.entryGcd (Iso.gramBlock x.1 x.2 k)).argmin id).getD 0,
    Poly.fp (by poly), fun P C decomposes m hm G ε hG pos le κ => ?_⟩, fun m hm S g hS hg => ?_⟩
  · exact (decomposes m hm G ε hG pos le κ).oneSided (f := id) (fun _ => rfl) (fun _ => id) fun V good =>
      isLeastScale_iff.2 (Sharp.isLeastScale_argmin hm hG (areIndecomposableBlocks_iff.1 good).1)
  · simpa only [isLeastScale_iff] using! Iso.isLeastScale_scalePair hm hS hg

section
variable [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] {P : Prog Empty Empty} {C : ℕ}

theorem abstract_barnesWall_of [∀ n, (elementsTask n).Method] [∀ n, (elementsUpToTask n).Method]
    [∀ n, (classBasisTask n).Method] [∀ n, (spanningTask n).Method] (h : Iso.ScaledIsometries P C) :
    Abstract_barnesWall_detailed := by
  obtain ⟨_, h⟩ := h
  refine ⟨⟨P, C, fun n n' G G' ε mem hG' pos le κ => ?_⟩, fun n G mem => ?_⟩
  swap
  · obtain ⟨pos, scale, -, X, eq, form, spans, binary⟩ := mem.trusted.exists_scaled
    obtain ⟨j, hj, rank, s, b, c, which, independent, span, hc, gram⟩ := mem
    refine ⟨_, pos, scale, X, eq, ⟨j, hj, rank, s, b, _, which, independent, span, mul_pos pos hc, fun i k => ?_⟩,
      binary, form.map_intCast, by
        rw [SpansMatrices, dualTwoStepGroup_eq (G := rational X) std_le_sharp]; exact spans.span⟩
    rw [mul_assoc, ← gram]
    exact (congrFun₂ eq i k).symm
  have lists := h n n' G G' ε mem.trusted hG' ⟨pos, le⟩
  simp only [← T_eq (one_le_two.trans mem.trusted.exists_scaled.2.2.1), ← T_eq le_rfl, isIsometry_iff]
  exact returns_all lists rfl κ

theorem randomCodes_of [Lagrange.Program] [Bab16.Methods] (h : Iso.SearchesRandomCodes P C) :
    Statement_randomCodes := by
  obtain ⟨_, h⟩ := h
  refine ⟨P, fun δ hδ c hc a => ?_⟩
  filter_upwards [h δ c a hδ hc, eventually_ge_atTop 1] with n likely pos even p prime le
  refine (likely even p prime le).trans (Nat.cast_le.2 ?_)
  have : Fact p.Prime := ⟨prime⟩
  refine Nat.card_le_card_of_injective (Subtype.map id ?_) (Subtype.map_injective _ Function.injective_id)
  intro D good Q lattice
  have ⟨gap, _, solves⟩ := good Q (isConstructionA_iff.1 lattice)
  exact ⟨gap_eq pos (isConstructionA_iff.1 lattice).posDef ▸ gap,
    fun Q' same κ short => returns_of_within fun input => solves κ short Q' input same⟩

end

section
variable [Lagrange.Program] {P P' : Prog Empty Empty} {C C' : ℕ}

theorem searchBoundFails_of (rotations : Iso.SearchesRotations P C) (barnesWall : Iso.SearchesBarnesWall P' C') :
    Statement_searchBoundFails :=
  ⟨⟨⟨P, fun n Q mono mem c pos a => searches_of (f := (c * ·)) (rotations.eventually n Q mono mem c pos a)⟩,
      fun n hn Q mem => gap_eq hn (Iso.Isometric.posDef mem .one) ▸ rotations.fails.2 n Q hn mem⟩,
    ⟨P', fun n Q mono mem c pos a =>
      searches_of (f := (c * ·)) (barnesWall.eventually n Q mono (fun i => (mem i).trusted) c pos a)⟩,
    fun n hn Q mem => gap_eq hn mem.trusted.posDef ▸ barnesWall.fails.2 n Q hn mem.trusted⟩

theorem distinguishingBoundFails_of (h : Iso.TellsScalePairs P C) : Statement_distinguishingBoundFails := by
  refine ⟨⟨P, fun m S g mono form two c pos a =>
      distinguishes_of (f := (c * ·)) (h.eventually_distinguishes m S g mono form two c pos a)⟩,
    fun m S g form two => sameInvariants_of (h.distinguishBoundFails.invariants m S g form two),
    fun a => (h.distinguishBoundFails.gap a).imp fun _ small m hm S g form two le short b => ?_⟩
  exact (gap_eq (by omega) (Iso.posDef_scalePair form (by omega) b)).trans_le
    (small m S g hm form two le (gap_eq (by omega) form ▸ short) b)

theorem lowerBoundsFail_of (search : Iso.SearchesRotations P C) (distinguish : Iso.TellsScalePairs P' C') :
    Abstract_lowerBoundsFail :=
  have mono := (Iso.isFamily_one ⊥).mono
  ⟨⟨isFamily_of (Iso.isFamily_one ⊥), P, fun c pos a => searches_of (f := (c * ·))
      (search.eventually _ (fun _ => 1) mono (fun _ => ⟨1, isUnit_one, by simp⟩) c pos a)⟩,
    fun b => isFamily_of (Iso.isFamily_scalePair ⊥ b),
    fun _ => (distinguish.distinguishBoundFails.invariants _ _ _ .one le_rfl).genus,
    P', fun c pos a => distinguishes_of (f := (c * ·)) (distinguish.eventually_distinguishes (· + 1) (fun _ => 1)
      (fun _ => 2) mono (fun _ => .one) (fun _ => le_rfl) c pos a)⟩

end

end QL.P01
