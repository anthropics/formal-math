/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.Five
import QL.Papers.P01.Pairs
import QL.P01.Exchange.Flags.Words
import QL.P01.Claims.Sharp
import QL.P01.SharpEnds.Words
import QL.Papers.P01.Hermite

/-! # Paper 1: Theorems 31.4, 39.6 and 40.3, from the statements on programs -/

public section

namespace QL.P01

open Matrix Pair Iso Exchange
open scoped Pointwise

variable {r : ℕ} {P : Crypto.Prog Empty Empty} {C e : ℕ}

/-! ## The lattice `Λ♮` -/

private theorem mem_hull {G : Square r ℚ} {N Q} {y : EightVectors r} :
    InEightfold G N Q y ↔ y ∈ Eight.hull G (integerVectors _) N Q := by
  rw [InEightfold, toBilin'_eq_bilin]
  constructor
  · rintro ⟨x, dual, first, second⟩
    have image :=
      mulVec_mem_act (g := Eight.graph _ Q) (L := Eight.power _ (Pair.sharp G (integerVectors _))) (x := x.uncurry) dual
    have left := Eight.comp_graph_inl (Q := Q) x.uncurry
    have right := Eight.comp_graph_inr (Q := Q) x.uncurry
    generalize Eight.graph _ Q *ᵥ x.uncurry = z at image left right
    rw [← sub_add_cancel y z]
    refine Submodule.add_mem_sup ?_ image
    rintro (a | b)
    · exact (congrArg (fun w => y.curry (.inl a) - w ∈ N) (left a)).mpr (first a)
    · exact (congrArg (fun w => y.curry (.inr b) - w ∈ N) (right b)).mpr (second b)
  · intro mem
    obtain ⟨n, hn, _, ⟨x, hx, rfl⟩, rfl⟩ := Submodule.mem_sup.1 mem
    have part (a w) (e : Eight.comp (Eight.graph _ Q *ᵥ x) a = w) : (n + Eight.graph _ Q *ᵥ x).curry a - w ∈ N :=
      (congrArg (· ∈ N) (e ▸ add_sub_cancel_right (Eight.comp n a) _)).mpr (hn a)
    exact ⟨x.curry, hx, fun a => part _ _ (Eight.comp_graph_inl x a), fun b => part _ _ (Eight.comp_graph_inr x b)⟩

private theorem eightfoldForm_eq {G : Square r ℚ} (y y') : eightfoldForm G y y' = (Eight.eight G).bilin y y' :=
  (Eight.bilin_eight y y').symm

private theorem discr_std {G : Square r} (hG : Matrix.PosDef G) :
    (Eight.discr (ratM G) (integerVectors _) : ℤ) = G.det := by
  have gram : gramOn (ratM G).bilin (1 : Square r ℚ).row = ratM G :=
    (gramQ_eq ..).trans (by rw [transpose_one, Matrix.one_mul, Matrix.mul_one])
  have := Eight.det_gram hG.map_intCast (std_le_sharp (G := G)) isBasis_one
  rw [gram] at this
  exact_mod_cast this.symm.trans (Int.cast_det G).symm

private theorem isFrame_cast {ι : Type} [Fintype ι] {S : Matrix ι ι ℚ} {L k R} (same : k = r) {v : Fin r → ι → ℚ}
    (h : Pair.IsFrame S L v R) : Pair.IsFrame S L (v ∘ Fin.cast same) R := by
  subst same
  exact h

private theorem enc_cast {α : Type} [Enc α] {k} (same : k = r) (v : Fin r → α) : enc (v ∘ Fin.cast same) = enc v := by
  subst same
  rfl

private theorem isFrame_hull {G : Square r} (hG : Matrix.PosDef G) {Q : Square 4} {v : Fin (8 * r) → EightVectors r}
    {R : ℚ}
    (mem : ∀ i, InEightfold (rational G) (integerVectors _) Q (v i)) (indep : LinearIndependent ℚ v)
    (near : ∀ i, ∃ u ∈ Submodule.span ℚ (v '' Set.Iio i), eightfoldForm (rational G) (v i - u) (v i - u) ≤ R) :
    Pair.IsFrame (Eight.eight (ratM G)) (Eight.hull (ratM G) (integerVectors _) (integerVectors _) Q) v R := by
  refine ⟨by simp, fun i => mem_hull.1 (mem i), indep, fun i => ?_⟩
  obtain ⟨u, hu, le⟩ := near i
  exact Rat.cast_le.2
    ((quad_gs_le_sub (Eight.posDef_eight hG.map_intCast) v i hu).trans ((eightfoldForm_eq ..).ge.trans le))

/-! ## `π`-lattices -/

section
variable {G Z G' Z' : Square r} {u : ℕ} {V : List (Square r)} {ε : ℚ}

private theorem flagOf_eq : flagOf V = flagOfBases V := List.map_congr_left fun _ _ => generated_eq _

private theorem IsPiPair.isPi (h : IsPiPair G Z e u) :
    IsPi (ratM G) (integerVectors _) (ratM Z) e ∧ corank (integerVectors _) (ratM Z) = u := by
  rw [IsPiPair] at h
  obtain ⟨form, pos, two_le, pow_le, index⟩ := h
  exact ⟨⟨form, inferInstance, std_le_sharp, fun _ => map_mulVec_mem_std Z, pos, two_le, pow_le⟩,
    (congrArg (Nat.log 2) index).trans (Nat.log_pow one_lt_two u)⟩

private theorem IsCompleteFlag.isFlag {l} (h : IsCompleteFlag Z u l) (rank : corank (integerVectors _) (ratM Z) = u) :
    Exchange.IsFlag (integerVectors _) (ratM Z) l := by
  rw [IsCompleteFlag] at h
  obtain ⟨length, zero, last, step⟩ := h
  subst rank
  refine ⟨length, ⟨zero, fun i hi => (step i hi).1.lt_of_ne fun same => ?_, last⟩, fun i hi => (step i hi).2⟩
  have two := (step i hi).2
  rw [show l.getD (i + 1) ⊥ = l.getD i ⊥ from same, AddSubgroup.relIndex_self] at two
  omega

private theorem commutantRank_eq (pos : 1 ≤ r) :
    Module.finrank ℤ (Exchange.ring (integerVectors _) (ratM Z) (integerVectors _) (ratM Z')) = commutantRank Z Z' := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.1 pos
  have sum : osum ℤ^r ℤ^r = integerVectors _ :=
    Submodule.ext fun y => (Sum.forall (p := fun i => ∃ n : ℤ, y i = n)).symm
  let cast : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℤ →ₗ[ℤ] Matrix _ _ ℚ := (Algebra.linearMap ℤ ℚ).mapMatrix
  have commutes M : M ∈ Subalgebra.centralizer ℤ {fromBlocks Z 0 0 Z'} ↔
      ratM M * Exchange.diag (ratM Z) (ratM Z') = Exchange.diag (ratM Z) (ratM Z') * ratM M := by
    have blocks : Exchange.diag (ratM Z) (ratM Z') = ratM (fromBlocks Z 0 0 Z') := by simp [ratM, fromBlocks_map]
    simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, blocks, ← Matrix.map_mul]
    exact eq_comm.trans ratM_injective.eq_iff.symm
  refine .trans (congrArg (fun S : Submodule ℤ _ => Module.finrank ℤ S) (Submodule.ext fun X => mem_ring.trans ?_))
    (Submodule.equivMapOfInjective cast ratM_injective
      (Subalgebra.centralizer ℤ {fromBlocks Z 0 0 Z'}).toSubmodule).finrank_eq.symm
  rw [sum]
  refine ⟨fun ⟨maps, same⟩ => ?_, ?_⟩
  · obtain ⟨M, rfl⟩ := exists_int_of_mulVec_mem_std maps
    exact ⟨M, (commutes M).2 same, rfl⟩
  · rintro ⟨M, mem, rfl⟩
    exact ⟨fun _ => map_mulVec_mem_std M, (commutes M).1 mem⟩

private theorem ArePiInputs.valid (h : ArePiInputs G Z G' Z' e u V ε) (pos : 1 ≤ r) :
    let q := PiData.query ⟨r, e, G, G', Z, Z', V, ε⟩
    q.Valid ∧ q.u = u ∧ q.D = commutantRank Z Z' := by
  obtain ⟨left, right, le, flag, eps⟩ := h
  exact ⟨⟨pos, left.isPi.1, right.isPi.1, left.isPi.2.trans right.isPi.2.symm, le,
    (flagOf_eq ▸ flag).isFlag left.isPi.2, eps⟩, left.isPi.2, commutantRank_eq pos⟩

private theorem flagGroup_eq {l} : flagGroup G Z l = FlagGroup (ratM G) (integerVectors _) (ratM Z) l :=
  Set.ext fun _ => and_congr_left' isLinearIsometry_iff

private theorem act_le : act (ratM Z) ℤ^r ≤ integerVectors _ :=
    act_le_iff.2 fun _ => map_mulVec_mem_std Z

private theorem residueGroup_eq : residueGroup G Z = ResidueGroup (ratM G) (integerVectors _) (ratM Z) := by
  rw [residueGroup]
  exact Set.ext fun _ => and_congr isLinearIsometry_iff (induces_refl_iff act_le).symm

/-- The isomorphism that `Θ` induces. -/
private theorem exists_induced {A B A' B' : Sublattice r} {Θ : Square r ℚ} (maps : ∀ x ∈ A, Θ *ᵥ x ∈ A')
    (kernel : ∀ x ∈ A, Θ *ᵥ x ∈ B' ↔ x ∈ B) (onto : ∀ y ∈ A', ∃ x ∈ A, Θ *ᵥ x - y ∈ B') :
    ∃ θ : Layer A B ≃+ Layer A' B', Exchange.Induces Θ θ := by
  let f : A →ₗ[ℤ] A' := (Θ.mulVecLin.restrictScalars ℤ).restrict maps
  let g : Layer A B →ₗ[ℤ] Layer A' B' := Submodule.mapQ _ _ f fun x hx => (kernel x x.2).2 hx
  refine ⟨.ofBijective g.toAddMonoidHom ⟨(injective_iff_map_eq_zero _).2 ?_, ?_⟩, fun x => ⟨maps x x.2, rfl⟩⟩
  · rintro ⟨x⟩ zero
    exact (Submodule.Quotient.mk_eq_zero _).2
      ((kernel x x.2).1 ((Submodule.Quotient.mk_eq_zero (B'.submoduleOf A') (x := f x)).1 zero))
  · rintro ⟨y⟩
    obtain ⟨x, hx, near⟩ := onto y y.2
    exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, (Submodule.Quotient.eq _).2 near⟩

end

/-- `ℤ^r` is a `π`-lattice for `π = 2`, `e = 1`. -/
example : IsPiPair (1 : Square r) 2 1 r := by
  have two : image (rational 2) ℤ^r = (2 : ℤ) • ℤ^r :=
    (congrArg (act · _) (by ext i j; simp [ofNat_apply])).trans act_two
  have one : ratM (1 : Square r) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  refine ⟨show (ratM 1).PosDef from one ▸ .one, le_rfl, two.ge, by rw [pow_one, two], ?_⟩
  rw [two, relIndex_two_smul (Submodule.IsLattice.fg (A := ℚ)), Submodule.IsLattice.finrank_of_pi ℚ,
    Fintype.card_fin]

/-! ## The theorems -/

variable [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method]

theorem theorem_31_4_of (h : Generators P C) : Theorem_31_4 := by
  obtain ⟨books, h⟩ := h
  refine ⟨P, C, fun r pos G V' B V ε R₁sq R₂sq Ω generators f => ?_⟩
  dsimp only
  rw [generated_eq, isometryGroup_eq, operatorRing_eq, toBilin'_eq_bilin]
  intro form det hε hε' frame frame' nonempty le two_le mul_le one_le pow_le
  have pair := (PairData.Valid.query (x := ⟨r, G, B, ε⟩) ⟨pos, form, det, hε, hε'⟩).pair
  refine ⟨(Sharp.exists_orthQ pair ⟨le, two_le, mul_le, one_le, pow_le⟩).imp fun _ => .imp_left .symm, fun κ => ?_⟩
  exact returns_generators (h ⟨⟨⟨r, G, B, ε⟩, V, V'⟩, Ω, generators⟩ R₁sq R₂sq f
    ⟨⟨pos, form, det, hε, hε'⟩, frame.isFrame form, frame'.isFrame form⟩ nonempty
    ⟨le, two_le, mul_le, one_le, pow_le⟩) rfl κ

theorem theorem_39_6_of (h : GeneratorsFromAnyBasis P C) : Theorem_39_6 := by
  obtain ⟨books, h⟩ := h
  refine ⟨P, C, fun m pos G Ω generators Q v ε j₀ => ?_⟩
  dsimp only
  rw [isometryGroup_eq, isAdmissibleChain_iff, operatorRing_eq]
  intro form nonempty length chain short root mem indep near hε hε' κ
  have card : Enumeration.card (Eight.Oct × Fin m) = 8 * m := by simp [Enumeration.card_eq]
  have term j : (generators.map fun l => Submodule.span ℤ {X | X ∈ l}).getD j ⊥ =
      .span ℤ {X | X ∈ generators.getD j []} := by
    rw [← List.getD_map (f := fun l => Submodule.span ℤ {X | X ∈ l})]
    simp
  have frame := isFrame_hull form.posDef mem indep near
  push_cast at frame
  have solved := returns_generators (x' := (unary m, G, Ω, generators, Q, v, ε))
    (h ⟨m, G, Ω, generators, Q, v ∘ Fin.cast card, ε⟩ j₀ pos length short nonempty form.posDef
      (funext term ▸ chain :) (fun i j => (discr_std form.posDef).dvd.trans (root i j))
      (isFrame_cast card frame) ⟨hε, hε'⟩)
    (congrArg₂ (fun t t' => t ⫶ _ ⫶ _ ⫶ _ ⫶ _ ⫶ t' ⫶ _) (enc_unary m) (enc_cast card v).symm) κ
  have product (f : ℕ → ℕ) : ((Eight.dims (generators.map fun l => .span ℤ {X | X ∈ l})).map f).prod =
      ∏ j ∈ Finset.range j₀, f (dimTwo (.span ℤ {X | X ∈ generators.getD j []})
        (.span ℤ {X | X ∈ generators.getD (j + 1) []})) := by
    simp only [Eight.dims, term, List.length_map, length, Nat.add_sub_cancel, List.map_map]
    rfl
  simp only [dimensionModTwo_eq]
  rw [← product fun μ => min _ (2 * μ) + _, ← term]
  exact solved

variable [Lagrange.Program]

theorem proposition_39_3_of (h : HullVectors P C) : Proposition_39_3 := by
  obtain ⟨books, h⟩ := h
  refine ⟨P, C, fun r pos G B ε => ?_⟩
  dsimp only
  rw [generated_eq, toBilin'_eq_bilin]
  intro form det integral hε hε' κ
  have card : 8 * r = Enumeration.card (Eight.Oct × Fin r) := by simp [Enumeration.card_eq]
  let f (o : Eight.HullOut (Fin r)) := (o.1, o.2.1 ∘ Fin.cast card, o.2.2 ∘ Fin.cast card)
  have same (o : Option (Eight.HullOut (Fin r))) : enc (o.map f) = enc o := by
    obtain _ | o := o
    exacts [rfl, congrArg₂ (fun s t => _ ⫶ _ ⫶ s ⫶ t) (enc_cast card _) (enc_cast card _)]
  rw [← T_eq le_rfl]
  refine returns_of_solves (h ⟨r, G, B, ε⟩ ⟨pos, form, det, hε, hε'⟩ integral) (congrArg (· ⫶ _) (enc_unary r))
    (fun o ok => ⟨o.map f, ?_, same o⟩) (fun o good => ⟨o.map f, by simpa using good, same o⟩) κ
  obtain _ | o := o
  · nofun
  rintro _ _ _ ⟨⟩
  obtain ⟨⟨pair, -, root⟩, basis, mem, indep, short⟩ := ok o rfl
  have : (ratL (rows B)).IsLattice ℚ := pair.latN
  have inj := Fin.cast_injective card
  have gram : (rational B * G * (rational B)ᵀ).det = Eight.discr G (ratL (rows B)) :=
    gramQ_eq G (ratM B) ▸ Eight.det_gram (N := ratL (rows B)) form (pair.le.trans integral) (e := ratM B)
      ⟨linearIndependent_rows_of_det_ne_zero ((det_map_ne_zero (Int.castRingHom ℚ).injective_int).2 det),
        (ratL_rows _).symm⟩
  refine ⟨fun i j => (root i j).imp fun z e => ?_, basis.indep.comp _ inj, fun y => ?_, indep.comp _ inj, fun i =>
    ⟨fun y hy => eightfoldForm_eq _ y ▸ Pair.mem_sharp.1 (mem _) y (mem_hull.1 hy), ?_⟩⟩
  · rw [gram]
    exact_mod_cast e
  · rw [mem_hull, Function.Surjective.range_comp (f := Fin.cast card) (finCongr card).surjective]
    exact SetLike.ext_iff.1 basis.spannedLattice_eq y
  · exact (eightfoldForm_eq ..).trans_le ((short (i.cast card)).trans_eq (by rw [Fintype.card_fin]; rfl))

theorem theorem_40_3a_of (h : FlagIsometries P C) : Theorem_40_3a := by
  obtain ⟨books, h⟩ := h
  refine ⟨P, C, fun m pos G Z G' Z' e u V ε lattices => ?_⟩
  obtain ⟨valid, rfl, rank⟩ := lattices.valid pos
  simp only [flagOf_eq, flagGroup_eq, ← rank, isLinearIsometry_iff]
  refine ⟨(twoGroups _ valid).1, fun V' flag κ => ?_⟩
  have solved := returns_of_solves (x' := (G, G', Z, Z', e, V, ε, V'))
    (h ⟨m, e, G, G', Z, Z', V, ε⟩ V' valid (flag.isFlag valid.corank.symm)) rfl
    (fun y ok => ⟨y, ok, rfl⟩) (fun y good => ⟨y, good, rfl⟩) κ
  simp only [T_eq le_rfl, Set.eq_empty_iff_forall_notMem] at solved
  simpa only [T, ite_true, one_mul] using! solved

theorem theorem_40_3b_of [Numbering] (h : AllPiIsometries P C) : Theorem_40_3b := by
  obtain ⟨books, h⟩ := h
  refine ⟨P, C, fun m pos G Z G' Z' e u V ε => ?_⟩
  intro H lattices κ
  obtain ⟨valid, rfl, rank⟩ := lattices.valid pos
  have solved := returns_of_solvesAs (h ⟨m, e, G, G', Z, Z', V, ε⟩ valid) (fun _ => id)
    (fun _ good => And.intro good.1 (areCosets_of (Φ := IsLinearIsometry G Z G' Z') good.1 (twoGroups _ valid).1
      fun g wanted => good.2 g (isLinearIsometry_iff.1 wanted))) κ
  simp only [T_eq le_rfl] at solved
  unfold TwoLists
  simp only [H, flagOf_eq, flagGroup_eq, ← rank, isLinearIsometry_iff]
  simpa only [T, ite_true, one_mul] using! solved

theorem theorem_40_3c_of (h : ResidueIsometries P C) : Theorem_40_3c := by
  obtain ⟨books, h⟩ := h
  refine ⟨P, C, fun m pos G Z G' Z' e u V ε => ?_⟩
  intro Λ lattices
  obtain ⟨valid, -, rank⟩ := lattices.valid pos
  simp only [Λ, residueGroup_eq, ← rank, isLinearIsometry_iff]
  refine ⟨(twoGroups _ valid).2, fun Θ kernel onto κ => ?_⟩
  obtain ⟨θ, induces⟩ := exists_induced (fun _ => map_mulVec_mem_std Θ) kernel onto
  have same φ : φ ∈ residueIsoms (ratM G) (ratM Z) (ratM G') (ratM Z') _ _ θ ↔
      φ ∈ IsomPi (ratM G) (integerVectors _) (ratM Z) (ratM G') (integerVectors _) (ratM Z') ∧
        ∀ x ∈ integerVectors _, ratM Θ *ᵥ x - φ *ᵥ x ∈ act (ratM Z') (integerVectors _) :=
    and_congr_right fun iso => induces_iff.trans (forall₂_congr fun x hx =>
      (link_eq induces).trans (and_iff_right ⟨hx, iso.1.mulVec_mem hx⟩))
  have solved := returns_of_solves (x' := (G, G', Z, Z', e, V, ε, Θ))
    (h ⟨m, e, G, G', Z, Z', V, ε⟩ Θ valid θ induces) rfl
    (fun y ok => ⟨y, And.intro (fun φ mem => (same φ).1 (ok.1 φ mem)) ok.2, rfl⟩)
    (fun y good => ⟨y, And.intro (fun none φ wanted => (good.1 none).le ((same φ).2 wanted)) good.2, rfl⟩) κ
  simp only [T_eq le_rfl] at solved
  simpa only [T, ite_true, one_mul] using! solved

end QL.P01
