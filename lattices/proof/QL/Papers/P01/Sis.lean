/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Letters
import QL.Lattice.Module.Ideals
public import PaperDetails.P01.PartTwo
public import QLStatement.P01.Abstract
public import QL.P01.NTRU.Lattice
import QL.P01.Main.PartTwo
import QL.P01.Main.Slopes
import QL.P01.LS15.Main
import QL.P01.NTRU.Text
import QL.P01.NTRU.RankTwo
import QL.P01.MLWE.Lattice
import QL.Given.Interp.Course
import QL.Papers.P01.Modules
import QL.Papers.P01.Runs
import QL.P01.Zero.Around
import QL.Lattice.Euclid.Flag.Basic
import QL.Lattice.Torus.Haar

/-! # Paper 1: Theorem D, Proposition 13.5, Corollaries 13.6 and 13.8, from the end theorems -/

public section

namespace QL.P01

open Crypto ModuleLattices Euclid

theorem theorem_Da : Theorem_Da := by
  obtain ⟨stop, T, paper⟩ := exists_budgeted
  have stops := paper.certifies.stops
  obtain ⟨J, circuits⟩ := stops.exists_dgsJobs
  obtain ⟨_, drawing⟩ := circuits.drawing paper
  obtain ⟨s, C, solves, -⟩ := exists_solution paper (circuits.samples stops) drawing
  refine ⟨s.prog, C, fun a d k q A words hd hk hq => .of_pos fun hw =>
    (solves a d k q A words hd hk hq hw).mono le_rfl fun y h => ⟨h.ne_zero, h.kernel, ?_, fun i j => ?_⟩⟩
  exacts [h.two_le, h.sup_le i j]

private theorem isLine_iff {Λ : ModuleLattice} {L} : IsSaturatedRankOne Λ L ↔ Λ.IsLine L :=
  ⟨fun ⟨⟨le, submodule, rank⟩, sat⟩ => ⟨le, sat.mem, submodule, rank⟩,
    fun h => ⟨⟨h.le, h.submodule, h.rank⟩, h.le, h.saturated⟩⟩

theorem corollary_13_6 : Corollary_13_6 := by
  intro Λ hk
  obtain ⟨ζ, realizes, module⟩ := Λ.exists_realizes
  rw [hk] at module
  have line {L} : IsSaturatedRankOne Λ L ↔ Euclid.IsLine Λ.n ζ L (spannedLattice Λ.b) :=
    isLine_iff.trans (ModuleLattices.isLine_iff realizes module)
  have dense {L} : IsSaturatedRankOne Λ L ∧ normalizedDet L < normalizedDet (spannedLattice Λ.b) ↔
      IsDenseLine Λ.n ζ L (spannedLattice Λ.b) :=
    ⟨fun h => ⟨line.1 h.1, h.2⟩, fun h => ⟨line.2 h.1, h.2⟩⟩
  have cyclic (x) : cyclicModule Λ x = cyc ζ (latticePoint Λ.b x) := by
    refine congrArg (fun f => Submodule.span ℤ (Set.range f)) (funext fun i => ?_)
    induction i with
    | zero => simpa using! pt_intCast (b := Λ.b) x
    | succ i ih =>
      rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, LinearIsometryEquiv.coe_mul, Function.comp_apply, ← ih]
      exact realizes.zeta _
  have mem (x) : latticePoint Λ.b x ∈ spannedLattice Λ.b := (lat_eq_latOf _).ge ⟨_, trivial, rfl⟩
  have ne {x} (hx : x ≠ 0) : latticePoint Λ.b x ≠ 0 := (map_ne_zero_iff _ realizes.latticePoint_injective).2 hx
  obtain ⟨semistable, unstable, theLine, chains⟩ := rankTwoModules _ _ ζ _ module
  simp only [dense, cyclic]
  simp only [line]
  refine ⟨semistable, fun x hx => unstable _ (mem x) (ne hx), fun h => (theLine h).imp fun L hL =>
    ⟨hL.filtration, hL.below, hL.only, hL.lines, fun x hx => hL.cyclic _ (mem x) (ne hx), hL.short⟩, fun stable => ?_⟩
  have canonical := (isCanonicalList_iff module.isLat).2 rfl
  obtain ⟨L, -, hL⟩ | ⟨two, -⟩ := chains _ canonical
  · exact absurd ⟨L, (hL.only L).2 rfl⟩ (semistable.1 stable)
  · exact two ▸ canonical

/-- The canonical filtration of a module lattice of rank two. -/
private theorem two_cases {Λ : ModuleLattice} (hk : Λ.k = 2) {chain} (canonical : IsFiltrationOf Λ chain) :
    let M := spannedLattice Λ.b
    (∃ L, chain.map (sublattice Λ.b) = [⊥, L, M] ∧
      ∀ L', IsSaturatedRankOne Λ L' ∧ normalizedDet L' < normalizedDet M ↔ L' = L) ∨
      chain.map (sublattice Λ.b) = [⊥, M] ∧ ∀ L', IsSaturatedRankOne Λ L' → normalizedDet M ≤ normalizedDet L' := by
  obtain ⟨semistable, -, unstable, stable⟩ := corollary_13_6 Λ hk
  have unique {Y} (hY : IsCanonicalList (spannedLattice Λ.b) Y) : chain.map (sublattice Λ.b) = Y :=
    ((isCanonicalList_iff Λ.isLat).1 canonical).trans ((isCanonicalList_iff Λ.isLat).1 hY).symm
  by_cases h : Semistable (spannedLattice Λ.b)
  · exact .inr ⟨unique (stable h), fun L hL => not_lt.1 fun lt => semistable.1 h ⟨L, hL, lt⟩⟩
  · obtain ⟨L, three, -, only, -⟩ := unstable h
    exact .inl ⟨L, unique three, only⟩

theorem corollary_13_6c : Corollary_13_6c := fun _ _ verifier Λ hk chain string accepted =>
  two_cases hk (by_contra fun wrong => Bool.noConfusion (accepted.unique (verifier.2.1 Λ chain string wrong)))

/-- Corollary 13.6 (c), with Corollary 9.9. -/
theorem theorem_Db_detailed_of {P V C₀ C} (theoremA : IsVerifierOfTheoremA V C₀) (time : PolyTime V C)
    (only : ∀ (Λ : ModuleLattice) Y (string : List Bool), ¬IsFiltrationOf Λ Y → Maps V C (Λ.data, Y, string) false)
    (filtration : ComputesFiltration P V C) : Theorem_Db_detailed := by
  refine ⟨V, C₀, theoremA, P, C, filtration, time, fun Λ hk =>
    ⟨fun κ hκ => (hk ▸ filtration Λ κ hκ :).mono le_rfl ?_,
      fun chain w length dense => only Λ chain w fun canonical => ?_⟩⟩
  · rintro ⟨chain, w⟩ ⟨⟨-, canonical⟩, certificate⟩
    exact (two_cases hk canonical).imp_right fun h => ⟨h.1, h.2, certificate⟩
  · obtain ⟨L, three, -⟩ | ⟨-, lines⟩ := two_cases hk canonical
    · simpa [length] using congrArg List.length three
    · exact dense ((corollary_13_6 Λ hk).1.2 fun ⟨L, line, lt⟩ => lt.not_ge (lines L line))

theorem theorem_Db_of (detailed : Theorem_Db_detailed) : Theorem_Db := by
  obtain ⟨verify, C₀, ⟨-, only, -⟩, P, C, filtration, time, -⟩ := detailed
  have le := le_max_right C₀ C
  refine ⟨P, verify, max C₀ C, ⟨time.mono le, fun Λ Y w wrong => (only Λ Y w wrong).mono (le_max_left ..)⟩,
    fun Λ κ hk => .of_pos fun hκ => (hk ▸ filtration Λ κ hκ :).mono (steps_mono Λ.one_le_n hκ le) ?_⟩
  rintro ⟨chain, w⟩ ⟨⟨written, canonical⟩, certificate⟩
  exact ⟨written, ModuleLattice.IsCertificate.mono certificate le, two_cases hk canonical⟩

section
variable {a q : ℕ} {h : NegacyclicMod (2 ^ a) q} {f g : Negacyclic ℤ (2 ^ a)}

theorem pairPoint_eq (u v : Negacyclic ℤ (2 ^ a)) : pairPoint u v = NTRU.vec u v := by
  ext ⟨_ | _, _⟩ <;> simp [pairPoint, ModuleLWE.Solution.point, ModuleLWE.Solution.coefficient, NTRU.vec, NTRU.pair]

private theorem exists_vec {y} (hy : y ∈ NTRU.lat h) : ∃ u v, NTRU.pair u v ∈ NTRU.ntru h ∧ y = NTRU.vec u v := by
  obtain ⟨z, hz, rfl⟩ := hy
  have pair : NTRU.pair (z (.inl 0)) (z (.inr 0)) = z := by
    funext i
    rcases i with i | i <;> obtain rfl := Subsingleton.elim i 0 <;> rfl
  exact ⟨_, _, pair.symm ▸ hz, congrArg (embedVec 1) pair.symm⟩

theorem ntruLattice_eq : ntruLattice h = NTRU.lat h := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun y hy => Submodule.subset_span ?_
  · rintro _ ⟨u, v, rfl, mem⟩
    exact pairPoint_eq u v ▸ ⟨NTRU.pair u v, mem, rfl⟩
  · obtain ⟨u, v, mem, rfl⟩ := exists_vec hy
    exact ⟨u, v, (pairPoint_eq u v).symm, mem⟩

/-- The text after Definition 13.7: `M_h` is `Λ_A^1` for `A = (h)`. -/
theorem ntruLattice_eq_congruenceLattice : ntruLattice h = congruenceLattice 1 !![h] :=
  ntruLattice_eq.trans ((NTRU.lat_eq_latA h).trans (Submodule.span_eq (MLWE.latA 1 !![h])).symm)

theorem pair_ne_zero (ne : (f, g) ≠ 0) : NTRU.pair f g ≠ 0 := fun zero =>
  ne (Prod.ext (congrFun zero (.inl 0)) (congrFun zero (.inr 0)))

theorem ntruSubmodule_eq (hq : q ≠ 0) (mem : NTRU.pair f g ∈ NTRU.ntru h) (ne : (f, g) ≠ 0) :
    ntruSubmodule h f g = NTRU.line h f g := by
  have line (u v) := NTRU.vec_mem_line (u := u) (v := v) hq mem (pair_ne_zero ne)
  refine le_antisymm (Submodule.span_le.2 ?_) fun y hy => Submodule.subset_span ?_
  · rintro _ ⟨inside, u, v, rfl, same⟩
    rw [ntruLattice_eq, pairPoint_eq] at inside
    exact pairPoint_eq u v ▸ (line u v).2 ⟨(embedVec_mem_modLat fun _ => one_ne_zero).1 inside, same⟩
  · have inside := ((NTRU.eq_line_iff hq mem (pair_ne_zero ne)).1 rfl).1.le hy
    obtain ⟨u, v, -, rfl⟩ := exists_vec inside
    exact ⟨ntruLattice_eq ▸ inside, u, v, (pairPoint_eq u v).symm, ((line u v).1 hy).2⟩

end

theorem corollary_13_8 : Corollary_13_8 := by
  intro a q h f g hq ne mem lt
  obtain ⟨L, only, chain⟩ := ntruFiltration a q h f g hq mem (pair_ne_zero ne)
  rw [ntruLattice_eq, ntruSubmodule_eq (by omega) mem ne,
    (only _).1 ((NTRU.eq_line_iff (by omega) mem (pair_ne_zero ne)).1 rfl)]
  exact chain lt

/-- The line has a basis, which is written by pairs of rows. -/
private theorem isSecretKey {a q : ℕ} {h f g : Fin (2 ^ a) → ℤ} (hq : q ≠ 0) (ne : (f, g) ≠ 0) (mem : InNTRU q h f g)
    (lt : normalizedDet (NTRU.line (Negacyclic.reduceCoefficients q (ofCoefficients h)) (ofCoefficients f)
      (ofCoefficients g)) < √q) :
    IsSecretKey q h f g := by
  have ne' : (ofCoefficients f, ofCoefficients g) ≠ 0 := fun zero => ne (Prod.ext
    (Negacyclic.ofCoefficients_bijective.1 ((congrArg Prod.fst zero).trans (by simp)))
    (Negacyclic.ofCoefficients_bijective.1 ((congrArg Prod.snd zero).trans (by simp))))
  obtain ⟨line, contains⟩ := (NTRU.eq_line_iff hq (NTRU.inNTRU_iff.1 mem) (pair_ne_zero ne')).1 rfl
  have exists_basis := Euclid.exists_isBasis ((NTRU.isModLat_lat hq _).isLat.mono line.le)
  rw [line.rk_eq] at exists_basis
  obtain ⟨b, basis⟩ := exists_basis
  choose u v _ coords using fun i => exists_vec (line.le (basis.mem i))
  let B : Matrix (Fin (2 ^ a * 2)) (Fin (2 ^ a)) ℤ :=
    fun r => (![u, v] (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1).coefficients
  have span : Submodule.span ℤ
      (Set.range fun i => NTRU.vec (ofCoefficients (rowPair B i).1) (ofCoefficients (rowPair B i).2)) =
      NTRU.line (Negacyclic.reduceCoefficients q (ofCoefficients h)) (ofCoefficients f) (ofCoefficients g) := by
    rw [← basis.spannedLattice_eq]
    refine congrArg (fun f => Submodule.span ℤ (Set.range f)) (funext fun i => ?_)
    simp only [B, rowPair, Equiv.symm_apply_apply, Matrix.cons_val, Negacyclic.ofCoefficients_coefficients, coords]
  obtain ⟨spans, det_lt⟩ := NTRU.spansLine_spec (B := B) hq ne mem
  have spansLine := spans.2 (span ▸ ⟨line, contains⟩)
  exact ⟨ne, mem, .inr ⟨B, spansLine, (det_lt spansLine).2 (span ▸ lt)⟩⟩

/-- A list of `2 n` members is the list of its `n` pairs. -/
private theorem eq_flatten {α : Type} (z : α) : ∀ (n : ℕ) (l : List α), l.length = n * 2 →
    l = (List.ofFn fun i : Fin n => [l.getD (2 * i) z, l.getD (2 * i + 1) z]).flatten
  | 0, [], _ => rfl
  | n + 1, [_], length => by simp [add_mul] at length
  | n + 1, x :: y :: l, length => by
    have rest := eq_flatten z n l (by simpa [add_mul] using length)
    simpa [List.ofFn_succ, mul_add, add_assoc] using rest

/-- An isometry maps the canonical filtration to the canonical filtration. -/
private theorem terms_img {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] {X : Submodule ℤ F} {φ : F →ₗ[ℝ] F'}
    (h : IsDiscreteLattice X) (isometry : ∀ x ∈ linearSpan X, ‖φ x‖ = ‖x‖) {Y} (h' : IsDiscreteLattice Y)
    (onto : linearImage φ X = Y) : terms h' = (terms h).map (linearImage φ) := by
  subst onto
  let e := isoLinearImage h isometry h'
  rw [terms, terms, ← e.len_eq, List.map_map]
  exact List.map_congr_left fun i _ => congrArg Subtype.val (e.map_term i).symm

/-- If the canonical filtration is `0 ⊊ L ⊊ Λ`, a chain as in Theorem D (b) is this one. -/
private theorem eq_of_three {Λ : ModuleLattice} (hk : Λ.k = 2) {L chain}
    (three : terms Λ.isLat = [⊥, L, spannedLattice Λ.b])
    (cases : (∃ L, chain = [⊥, L, spannedLattice Λ.b] ∧
      ∀ L', IsSaturatedRankOne Λ L' ∧ normalizedDet L' < normalizedDet (spannedLattice Λ.b) ↔ L' = L) ∨
      ∀ L', IsSaturatedRankOne Λ L' → normalizedDet (spannedLattice Λ.b) ≤ normalizedDet L') :
    chain = [⊥, L, spannedLattice Λ.b] := by
  obtain ⟨-, -, unstable, stable⟩ := corollary_13_6 Λ hk
  obtain ⟨L', canonical, -, only, -⟩ := unstable fun semistable => by
    simpa using congrArg List.length (((isCanonicalList_iff Λ.isLat).1 (stable semistable)).trans three)
  obtain rfl : L' = L := by simpa using ((isCanonicalList_iff Λ.isLat).1 canonical).trans three
  have dense := (only L').2 rfl
  obtain ⟨L, found, unique⟩ | lines := cases
  · exact (unique _).1 dense ▸ found
  · exact (dense.2.not_ge (lines _ dense.1)).elim

/-- The canonical filtration of a module lattice that writes `M_h`. -/
private theorem terms_ntru {a q : ℕ} {h : NegacyclicMod (2 ^ a) q} {f g : Negacyclic ℤ (2 ^ a)} (hq : 2 ≤ q)
    (ne : (f, g) ≠ 0) (mem : Negacyclic.reduceCoefficients q g = Negacyclic.reduceCoefficients q f * h)
    (lt : normalizedDet (ntruSubmodule h f g) < √q) {Λ : ModuleLattice} {φ : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin Λ.r)}
    (onto : linearImage φ (ntruLattice h) = spannedLattice Λ.b)
    (isometry : ∀ x ∈ linearSpan (ntruLattice h), ‖φ x‖ = ‖x‖) :
    terms Λ.isLat = [⊥, linearImage φ (ntruSubmodule h f g), spannedLattice Λ.b] := by
  have pos : q ≠ 0 := by omega
  have module := NTRU.isModLat_lat pos h
  rw [ntruSubmodule_eq pos mem ne] at lt ⊢
  rw [ntruLattice_eq] at onto isometry
  rw [terms_img module.isLat isometry Λ.isLat onto,
    module.terms_eq_of_denseLine (NTRU.isDenseLine_of_nd_lt pos mem (pair_ne_zero ne) lt), ← onto]
  simp [linearImage]

theorem theorem_D_NTRU_detailed : Theorem_D_NTRU_detailed := by
  refine ⟨fun P V C finds a q h f g hq ne mem lt Λ φ hk onto isometry κ hκ =>
    ((finds.2 Λ hk).1 κ hκ).mono le_rfl fun _ cases =>
      eq_of_three hk (terms_ntru hq ne mem lt onto isometry) (cases.imp_right (·.2.1)), ?_⟩
  obtain ⟨stop, T, paper⟩ := exists_budgeted
  obtain ⟨s, C, line, -⟩ := NTRU.exists_ntruLine paper.certifies.stops
  refine ⟨s.prog, C, fun a q h f g words hq hw ne mem lt => ?_⟩
  rw [map_mul] at mem
  obtain ⟨f, rfl⟩ := Negacyclic.ofCoefficients_bijective.2 f
  obtain ⟨g, rfl⟩ := Negacyclic.ofCoefficients_bijective.2 g
  have pos : q ≠ 0 := by omega
  have ne' : (f, g) ≠ 0 := fun zero => ne (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj zero; simp)
  have mem' : InNTRU q h f g := NTRU.inNTRU_iff.2 mem
  rw [ntruSubmodule_eq (f := ofCoefficients f) (g := ofCoefficients g) pos mem ne] at lt ⊢
  have spans {B} (hB : SpansLine q h f g B) := (NTRU.eq_line_iff pos mem (pair_ne_zero ne)).2
    ((NTRU.spansLine_spec pos ne' mem').1.1 hB)
  have key := isSecretKey pos ne' mem' lt
  refine (line.solves a q words h hq hw).mono le_rfl fun o ⟨_, found⟩ => ?_
  obtain ⟨rows, rfl, length, hB⟩ := found f g key
  refine ⟨fun i => ofCoefficients (rows.getD (2 * i) 0), fun i => ofCoefficients (rows.getD (2 * i + 1) 0),
    by simpa only [Negacyclic.coefficients_ofCoefficients, Option.some.injEq] using eq_flatten 0 _ rows length,
    (spans hB).symm.trans ?_⟩
  refine congrArg (fun f => Submodule.span ℤ (Set.range f)) (funext fun i => ?_)
  beta_reduce
  rw [pairPoint_eq, add_comm (2 * i.1) 1]
  conv_rhs => rw [← zero_add (2 * i.1), ← add_assoc]
  rfl

private theorem getD_flatten {α : Type} (z : α) : ∀ (n : ℕ) (u v : Fin n → α) (i : Fin n),
    let l := (List.ofFn fun i => [u i, v i]).flatten
    l.getD (2 * i) z = u i ∧ l.getD (2 * i + 1) z = v i
  | _ + 1, _, _, ⟨0, _⟩ => by simp [List.ofFn_succ]
  | n + 1, u, v, ⟨i + 1, lt⟩ => by
    simpa [List.ofFn_succ, mul_add] using getD_flatten z n (u ·.succ) (v ·.succ) ⟨i, Nat.lt_of_succ_lt_succ lt⟩

theorem theorem_D_NTRU : Theorem_D_NTRU := by
  refine ⟨fun P V C finds a q h f g hq ne mem lt Λ φ κ hk onto isometry => (finds.2 Λ κ hk).mono fun _ cases =>
    eq_of_three hk (terms_ntru hq ne mem lt onto isometry) (cases.2.2.imp_right (·.2)), ?_⟩
  obtain ⟨Q, C, finds⟩ := theorem_D_NTRU_detailed.2
  let ι := Σ a q : ℕ, NegacyclicMod (2 ^ a) q
  let lifted (i : ι) (j) : ℤ := (i.2.2.coefficients j).cast
  let pairs (i : ι) (o : Option (List (Fin (2 ^ i.1) → ℤ))) := List.ofFn fun j : Fin (2 ^ i.1) =>
    (ofCoefficients ((o.getD []).getD (2 * j) 0), ofCoefficients ((o.getD []).getD (2 * j + 1) 0))
  have given := Poly.given (x := fun i : ι => (i.2.1, i.2.2))
  have degree := given.snd.cyc_degree
  have rows : PolyDec (.given fun i : ι => (i.2.1, i.2.2)) fun i => Option (List (Fin (2 ^ i.1) → ℤ)) :=
    (PolyDec.pi (.fin degree) .int).list.option
  have read : Poly ((Ctx.given fun i : ι => (i.2.1, i.2.2)).all fun _ => BinaryTree) fun p =>
      (dec p.2.1 : Option (List (Fin (2 ^ p.1.1) → ℤ))) := rows
  have back : Poly ((Ctx.given fun i : ι => (i.2.1, i.2.2)).all fun _ => BinaryTree) fun p =>
      pairs p.1 (dec p.2.1) := by poly
  obtain ⟨P, C', around⟩ := SolvesWithin.exists_around Q C (x := fun i : ι => (2 ^ i.1, i.2.1, lifted i))
    (g := fun i t => enc (pairs i (dec t))) (k := fun _ => 2) (by poly) back
    (fun _ => Nat.one_le_two_pow) (fun _ => one_le_two) 1 degree.toPoly (.const 2) (fun _ => le_rfl)
    fun _ => (one_mul _).ge
  refine ⟨P, C', fun a q h f g κ hq ne mem lt => ?_⟩
  have same : Negacyclic.reduceCoefficients q (ofCoefficients (lifted ⟨a, q, h⟩)) = h := by
    rw [Negacyclic.reduceCoefficients, Negacyclic.map_ofCoefficients]
    simp [lifted]
  refine .of_pos fun _ => around ⟨a, q, h⟩ _ _ _ _ ?_
    (fun κ hκ => finds a q _ f g κ hq hκ ne (by rwa [map_mul, same]) (same.symm ▸ lt)) κ
  rintro _ ⟨u, v, rfl, spans⟩
  refine ⟨List.ofFn fun j => (u j, v j), same ▸ spans.trans ?_, congrArg enc ?_⟩
  · congr 1
    ext
    simp [List.mem_ofFn']
  · simp only [pairs, Dec.dec_enc, Option.getD_some, getD_flatten, Negacyclic.ofCoefficients_coefficients]

private theorem MeetsTheoremBb.solves {P C} (sivp : MeetsTheoremBb P C) (Λ : ModuleLattice)
    (κ : ℕ) (F α ε : ℝ) (pos : 0 < α) (rate : α ≤ F / √Λ.n) (nine : 9 ≤ Λ.r) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    let γ := √(8 * Λ.r * Λ.k) * F / α
    √8 * Λ.r ≤ γ ∧ 3 / 2 * approximationFactor Λ.r ≤ √8 * Λ.r ∧
      SolvesWithZeroError P κ Λ.data (steps C Λ.n (Λ.k + 1) κ) fun y : List (Fin Λ.r → ℤ) =>
        SpansFully Λ y ∧ ∀ v ∈ y, ‖latticePoint Λ.b v‖ ≤ γ * smoothingParameter ε (spannedLattice Λ.b) := by
  intro γ
  have factor : γ = LS15.gamma Λ.n Λ.k F α := by
    unfold γ
    rw [LS15.gamma, Λ.rank, Nat.cast_mul, mul_comm (Λ.k : ℝ)]
  obtain ⟨large, wide, solves⟩ := Λ.solvesGIVP_of_short nine pos rate hε hε'
  refine ⟨factor ▸ large, wide, (sivp Λ κ).mono fun y ⟨full, short⟩ => ⟨full, fun v hv => ?_⟩⟩
  obtain ⟨j, rfl⟩ := List.get_of_mem hv
  exact factor ▸ (solves y full fun j => (short j).1).le j

theorem proposition_13_5a_detailed : Proposition_13_5a_detailed :=
  fun _ _ sivp f _ Λ _ κ α ε pos _ _ nine hε hε' _ rate => sivp.solves Λ κ (f Λ.n) α ε pos rate nine hε hε'

theorem proposition_13_5a : Proposition_13_5a :=
  have ⟨P, C, sivp⟩ := theorem_Bb
  ⟨P, C, sivp.solves⟩

theorem determined {n q d M : ℕ} [NeZero n] {α p : ℝ} (h : SamplesDetermineSecret n q d α M p) :
    LS15.Determined n q d α M p := by
  obtain ⟨m, hm, 𝒜, markov, finds⟩ := h
  refine ⟨m, hm, 𝒜, markov, ?_⟩
  rintro s _ ⟨r, widths, rfl⟩
  exact finds s r widths

theorem proposition_13_5b : Proposition_13_5b := by
  intro f hf c e
  filter_upwards [LS15.largeRates f hf c e] with a void d q α _ hd pos lt modulus large
  obtain ⟨-, near, hidden⟩ := void d q α hd ⟨pos, lt, modulus⟩ large
  have haar (ν : MeasureTheory.Measure (LS15.Torus (2 ^ a))) (_ : MeasureTheory.IsProbabilityMeasure ν)
      (_ : ν.IsAddLeftInvariant) := eq_haar ν
  exact ⟨fun uniform probability invariant => haar uniform probability invariant ▸ near, mt determined hidden⟩

/-! ## The hypotheses can be met -/

/-- There are module lattices of rank two, and of rank at least `9` over `ℤ`. -/
example : ∃ Λ : ModuleLattice, Λ.k = 2 ∧ 9 ≤ Λ.r := by
  obtain ⟨valid, rank⟩ := (MLWE.realizes_givenA (ωsq := 1) (n := 2 ^ 3) (q := 2) !![0] one_ne_zero
    (by simp)).valid_two (MLWE.isModLat_latA (d := 1) (m := 1) two_ne_zero one_ne_zero _)
  exact ⟨.ofValid valid (one_le_two.trans_eq rank.symm), rank, (by decide : 9 ≤ (1 + 1) * 2 ^ 3)⟩

/-- Every NTRU lattice is mapped by an isometry onto a module lattice of rank two. -/
example (a q : ℕ) (hq : 2 ≤ q) (h : NegacyclicMod (2 ^ a) q) :
    ∃ (Λ : ModuleLattice) (φ : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin Λ.r)), Λ.k = 2 ∧
      linearImage φ (ntruLattice h) = spannedLattice Λ.b ∧ ∀ x ∈ linearSpan (ntruLattice h), ‖φ x‖ = ‖x‖ := by
  have : NeZero q := ⟨by omega⟩
  have realizes := MLWE.realizes_givenA (ωsq := 1) !![h] one_ne_zero (by simp)
  obtain ⟨valid, rank⟩ := realizes.valid_two (MLWE.isModLat_latA (d := 1) (m := 1) (NeZero.ne q) one_ne_zero _)
  let Λ := ModuleLattice.ofValid valid (one_le_two.trans_eq rank.symm)
  obtain ⟨φ, image, isometry⟩ :=
    exists_isometry realizes.linearIndependent (realizes.gram_eq.trans Λ.isGram.gram_eq.symm)
  rw [ntruLattice_eq, NTRU.lat_eq_latA, ← realizes.lat_eq]
  exact ⟨Λ, φ, rank, (image ⊤).trans (lat_eq_latOf _).symm, isometry⟩

/-- The key `(1, 0)` of `h = 0` meets the hypotheses of Corollary 13.8 for `q = 2`. -/
example (a : ℕ) : let f : Negacyclic ℤ (2 ^ a) := 1; let g : Negacyclic ℤ (2 ^ a) := 0
    (f, g) ≠ 0 ∧ Negacyclic.reduceCoefficients 2 g = Negacyclic.reduceCoefficients 2 f * 0 ∧
      ((Algebra.norm ℤ (f * Negacyclic.conjugate f + g * Negacyclic.conjugate g) : ℤ) : ℝ) ^ (1 / (2 ^ a : ℕ) : ℝ) <
        2 := by
  simp

/-- `f(n) = log n` grows faster than `√(log n)`. -/
example : GrowsFasterThanRootLog fun n => Real.log n := by
  refine (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)))).congr fun a => ?_
  exact (Real.div_sqrt ..).symm

end QL.P01
