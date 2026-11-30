/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Eight.Isometry.Any
import QL.P01.Eight.Isometry.Blocks
import QL.P01.Adjoint.Decomposition.Split
import QL.P01.Pair.PolyReduced
import QL.P01.Adjoint.Decomposition.PairPolyRing
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.P01.Adjoint.Decomposition.Groups
import QL.Num.Logs.Basic
import QL.Lattice.Euclid.Sub.Primitive

/-! # The proofs of Theorem 31.2 (b) and Theorem 31.1 (Section 39.2) -/

public section

namespace QL.Eight

open Matrix QL.Pair Alg Module
open scoped Pointwise

@[instance_reducible] noncomputable instance : InterfaceCode Dec := @instInterfaceCodeAdd hullSig split2Sig _ _

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)}

omit [DecidableEq ι] in
/-- PAPER. Section 39.1, before Definition 39.1, and the proof of Theorem 31.2 (b): `a` is a positive integer with
`a b(L, N) ⊆ ℤ`. -/
theorem le_sharp_denominator (h : IsPair S N L) :
    0 < denominator S L N ∧ L ≤ Pair.sharp ((denominator S L N : ℚ) • S) N := by
  have fL := h.latL.fg
  have fN := h.latN.fg
  refine ⟨Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Rat.den_pos _, ?_⟩
  have key i j : ((denominator S L N : ℚ) • S).bilin (zBasis L i) (zBasis N j) ∈ (1 : Submodule ℤ ℚ) := by
    obtain ⟨c, hc⟩ : (S.bilin (zBasis L i) (zBasis N j)).den ∣ denominator S L N :=
      .trans (Finset.dvd_prod_of_mem (fun j => (S.bilin (zBasis L i) (zBasis N j)).den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (S.bilin (zBasis L i) (zBasis N j)).den) (Finset.mem_univ i))
    refine ⟨c * (S.bilin (zBasis L i) (zBasis N j)).num, ?_⟩
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hc, Nat.cast_mul, smul_eq_mul, mul_right_comm,
      mul_comm (Nat.cast (Rat.den _)), Rat.mul_den_eq_num]
    simp [mul_comm]
  generalize (denominator S L N : ℚ) • S = S' at key
  have products : Submodule.map₂ (S'.bilin.restrictScalars₁₂ ℤ ℤ) L N ≤ 1 := by
    rw [← (isBasis_zBasis fL).spannedLattice_eq, ← (isBasis_zBasis fN).spannedLattice_eq, Submodule.map₂_span_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact key i j
  exact fun x hx y hy => products (Submodule.apply_mem_map₂ _ hx hy)

omit [Enumeration ι] in
theorem IsHull.back_act {Q} (h : IsHull S N L Q) {p} (hp : p ∈ BB S L N) :
    back L (act (eight p) (Pair.sharp (eight S) (hull S L N Q))) = act p L := by
  refine le_antisymm ?_ (act_le_iff.2 fun x hx => ⟨h.pair.le (hp.2.2 x hx), _, h.slot_mem_sharp hx, ?_⟩)
  · rintro y ⟨hy, z, -, e⟩
    have : p *ᵥ comp z (.inl 0) = y := (comp_eight_mulVec ..).symm.trans ((congrArg (comp · _) e).trans (comp_slot ..))
    exact ⟨y, hy, by rw [← this]; exact (mulVec_mulVec ..).trans (by rw [hp.1])⟩
  · have same a : comp (eight p *ᵥ slot (.inl 0) *ᵥ x) a = comp (slot (.inl 0) *ᵥ p *ᵥ x) a := by
      rw [comp_eight_mulVec, comp_slot, comp_slot]
      split_ifs <;> simp
    exact funext fun y => congrFun (same y.1) y.2

variable (S) in
/-- The parameters and the input of the decomposition circuit, for an output `x` of the algorithm of Proposition 39.3
and the lattice `J` with the basis in `x`. -/
noncomputable abbrev hullQuery (J : Submodule ℤ (Oct × ι → ℚ)) (x : HullOut ι) :
    GenQuery (Enumeration.card (Oct × ι)) (Oct × ι) := splitQuery S J (Pair.sharp (eight S) J) x.2.1 x.2.2

/-- Proof of 31.2 (b): the pair `J ⊆ J^♯` has rank `8r`, with `R = 96² r²` and `dim 𝔯 / 𝔠̃ ≤ 4 k r`, by 39.4 (c), where
`k₀ ≤ k`. -/
theorem HullOk.validTwo {x : HullOut ι} (h : HullOk S L N x) :
    (hullQuery S (.span ℤ (Set.range x.2.1)) x).ValidTwo (kOf L N) := by
  rw [show Submodule.span ℤ _ = _ from h.basis.spannedLattice_eq]
  have hull := h.isHull
  have pair := hull.isPair
  have dual := pair.latL
  have rank : 1 ≤ Fintype.card ι := have := hull.pair.pos; Fintype.card_pos
  have k_le : kOf L N ≤ Fintype.card ι := max_le rank (Four.kZero_le hull.pair)
  have one_le : (1 : ℚ) ≤ 96 * Fintype.card ι := by exact_mod_cast (by omega : 1 ≤ 96 * Fintype.card ι)
  have radius : ((96 * Fintype.card ι) ^ 4 : ℚ) / (96 * Fintype.card ι) ^ 2 = (96 * Fintype.card ι) ^ 2 := by
    field_simp
  have single A (hA : A ∈ endStr (unitLists ι)) : A.card = 1 := have ⟨_, _, e⟩ := mem_unitLists.1 hA; e ▸ rfl
  have kZero_le : Four.kZero L N ≤ kOf L N := le_max_right ..
  have dim_le : 2 * Four.kZero L N * (2 * Fintype.card ι - Four.kZero L N) ≤ 4 * kOf L N * Fintype.card ι :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 kZero_le) (Nat.sub_le ..)).trans_eq (by ring)
  exact
    { params :=
        { one_le_r := by rw [card_oct]; omega
          one_le_D := Nat.one_le_pow _ _ rank
          D_le := Nat.pow_le_pow_left (by rw [card_oct]; omega) 2
          len_le := Nat.mul_pos four_pos (Nat.pow_pos (by rw [card_oct]; omega))
          mem := nofun
          R₁_pos := pow_pos (one_pos.trans_le one_le) 2
          one_le_R := one_le_pow₀ one_le }
      pair
      endStr A hA := Finset.card_pos.1 (single A hA).ge
      rank := hull.finrank_rr
      length := rfl
      chain := (isChain_zero_iff (rr_mul_rr pair.le)).2 rfl
      dim := nofun
      index := (relIndex_two_smul pair.fg_rr).trans (congrArg _ hull.finrank_rr)
      frame := h.isFrame
      frame' := { h.isFrame with
        short i := (h.isFrame.short i).trans_eq ((congrArg _ radius).symm.trans (Rat.cast_div ..)) }
      basis := isBasis_rankBasis (L := Pair.sharp _ _) h.isFrame.card
      basis' := h.basis
      zero := rfl
      single
      one_le := le_max_left ..
      le := by rw [card_oct]; omega
      border := ((hull.border rfl rfl).trans dim_le).trans (by
        rw [card_oct]; nlinarith [Nat.zero_le (kOf L N * Fintype.card ι)]) }

omit [DecidableEq ι] in
private theorem hullIn (h : IsPair S N L) {ε : ℚ} (hε : SmallEps ε) :
    HullIn ((denominator S L N : ℚ) • S) L N (ε / 2) :=
  have ⟨pos, le⟩ := le_sharp_denominator h
  ⟨{ h with posDef := h.posDef.smul (Nat.cast_pos.2 pos) }, le, hε.half⟩

omit [Enumeration ι]

omit [DecidableEq ι] in
private theorem bbe_nil : BBE S L N [] = BB S L N := Set.inter_eq_left.2 fun _ h => rr_nil.ge h.2.2

section
variable {a : ℚ} {l : List (Submodule ℤ (ι → ℚ))} (ha : 0 < a)
include ha
omit [DecidableEq ι]

/-- The summands for `a b` are those for `b`. -/
private theorem summandsOk_of_smul (h : SummandsOk (a • S) L N l) : SummandsOk S L N l :=
  ⟨fun P hP => (isSummand_smul ha).1 (h.summand P hP), h.le, h.orth.imp (·.trans_eq (perp_smul ha))⟩

private theorem summandsAll_of_smul (h : SummandsAll (a • S) L N l) : SummandsAll S L N l := by
  simpa only [SummandsAll, LinearMap.BilinForm.IsIndecomposable, isSummand_smul ha] using h

end

variable {Q : Matrix (Fin 4) (Fin 4) ℤ} (h : IsHull S N L Q) {J : Submodule ℤ (Oct × ι → ℚ)} (hJ : J = hull S L N Q)
  {l : List (Submodule ℤ (Oct × ι → ℚ))}
include h hJ

/-- The members are the `p^(8) J^♯` for pairwise orthogonal nonzero `p ∈ 𝔅(L, N)`. -/
private theorem splitOk_back (ok : SplitOk (eight S) (Pair.sharp (eight S) J) J (endStr (unitLists ι)) l) :
    SplitOk S L N [] (l.map (back L)) := by
  subst hJ
  obtain ⟨ps, mem, orth, rfl⟩ := ok
  obtain ⟨ps, rfl⟩ : ∃ qs : List (Matrix ι ι ℚ), ps = qs.map eight := ⟨ps.map corner, by
    rw [List.map_map]
    refine (List.map_id ps).symm.trans (List.map_congr_left fun p hp => ?_)
    obtain ⟨p, -, rfl⟩ := h.atoms.1.surjOn (mem p hp).1
    simp⟩
  have proj p (hp : p ∈ ps) : p ∈ BB S L N :=
    have ⟨_, h', e⟩ := h.atoms.1.surjOn (mem _ (List.mem_map_of_mem hp)).1
    eight_injective e ▸ h'
  have zero : eight (0 : Matrix ι ι ℚ) = 0 := map_zero (eightHom ι)
  refine ⟨ps, fun p hp => ⟨bbe_nil.ge (proj p hp), fun e => (mem _ (List.mem_map_of_mem hp)).2 (e ▸ zero)⟩,
    (List.pairwise_map.1 orth).imp fun e => eight_injective ((eight_mul ..).trans (e.trans zero.symm)), ?_⟩
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun p hp => h.back_act (proj p hp)

/-- If the `p^(8)` are the atoms, so are the `p`. -/
private theorem splitAll_back (all : SplitAll (eight S) (Pair.sharp (eight S) J) J (endStr (unitLists ι)) l) :
    SplitAll S L N [] (l.map (back L)) := fun P => by
  subst hJ
  rw [SplitAll, ← h.atoms.2.image_eq] at all
  rw [bbe_nil, List.mem_map]
  refine ⟨fun ⟨P', hP', e⟩ => ?_, fun ⟨p, hp, e⟩ => ⟨_, (all _).2 ⟨_, ⟨p, hp, rfl⟩, rfl⟩, (h.back_act hp.1).trans e⟩⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := (all _).1 hP'
  exact ⟨p, hp, (h.back_act hp.1).symm.trans e⟩

end

/-- The form `a b`. -/
noncomputable abbrev scaledForm (q : PairQuery) : Matrix (Fin q.r) (Fin q.r) ℚ := (denominator q.S q.L q.N : ℚ) • q.S

/-- The call to the decomposition circuit. -/
noncomputable abbrev splitCall (q : PairQuery) (a : ℕ) (x : HullOut (Fin q.r)) : split2Sig.Query :=
  ((hullQuery ((a : ℚ) • q.S) (.span ℤ (Set.range x.2.1)) x).call (octIx (.fin q.r)), kOf q.L q.N)

/-- The call is valid, the pair has rank `8r`, `k ≤ r`, and `R = 96² r²`. -/
@[expose] def SplitCall (q : split2Sig.Query) : Prop :=
  split2Task.Valid q ∧ ∃ r, q.1.rank = 8 * r ∧ q.2 ≤ r ∧ q.1.query.Rsq = (96 * r) ^ 4

/-- A bound for the number of calls and rounds. -/
@[expose] def summandsEvents (q : PairQuery) : ℕ := 1 + (2 * repeats (q.ε / 2) + 1)

/-- Theorem 31.2 (b): the output. -/
theorem implements_summands :
    summandsTask.Implements (hullTask.ans.add split2Task.ans) (hullTask.laws.add split2Task.laws) summands := by
  refine ⟨fun q h => ?_, fun q h => ?_⟩ <;> have hi : hullTask.Valid (hullCall q (scaledForm q)) :=
    hullIn h.pair h.eps <;>
    have ha : (0 : ℚ) < denominator q.S q.L q.N := Nat.cast_pos.2 (le_sharp_denominator h.pair).1
  · refine .step_bind <| .step_bind <|
      .bind (.inl (hullTask.sure_ask hi)) fun | none, _ => .pure ⟨nofun, nofun, .nil⟩ | some x, hx => ?_
    refine .step_bind <| .step_bind <| .step_bind ?_
    rintro _ ⟨l, o, last⟩
    obtain rfl := out_step.1 last
    have hx := hx x rfl
    have ok := sure_longest (split2Task.sure_ask (q := splitCall q _ x) hx.validTwo) l (out_inr.1 o)
    exact summandsOk_of_smul ha ((splitOk_back hx.isHull hx.basis.spannedLattice_eq ok).summands hi.pair)
  · refine (prob_bind_le (prob_inl.trans_le (prob_ask_hull hi)) (r' := .ofReal (q.ε / 2 : ℚ)) ?_).trans_eq
      h.eps.ofReal_half
    rintro (_ | x) o hx
    · exact (hx rfl).elim
    have hx : HullOk _ q.L q.N x := Task.ans_of_laws (T := hullTask) (out_inl.1 o) hi x rfl
    have valid : split2Task.Valid (splitCall q _ x) := hx.validTwo
    refine le_trans ?_ (prob_longest (line := [31, 2, 2, 6]) valid.pair (fun _ _ => Task.ans_of_laws)
      (split2Task.sure_ask valid)
      (split2Task.prob_ask valid) hi.eps.1)
    exact (prob_inr (P := fun l => ¬summandsTask.Good q (List.map (back q.L) l))).trans_le
      (prob_mono fun l _ => mt fun g =>
        summandsAll_of_smul ha ((splitAll_nil hi.pair).1 (splitAll_back hx.isHull hx.basis.spannedLattice_eq g)))

/-- Theorem 31.2 (b): the calls. -/
theorem asks_summands {q : PairQuery} (h : q.Valid) : (summands q).Asks (hullTask.ans.add ⊤) (Sum.elim
    (fun x => (hullTask.Valid x ∧ x.r = q.r) ∧ x = hullCall q (scaledForm q))
    fun x => SplitCall x ∧ x.1.rank = 8 * q.r ∧ x.2 = kOf q.L q.N) := by
  have hin : hullTask.Valid (hullCall q (scaledForm q)) := hullIn h.pair h.eps
  have rank : Fintype.card (Fin q.r) = q.r := Fintype.card_fin _
  refine .step_bind <| .step_bind (.bind (.inl (.ask ⟨⟨hin, rank⟩, rfl⟩)) ?_)
  rintro (_ | x) o
  · exact .pure
  have hk : kOf q.L q.N ≤ q.r := max_le (Fin.pos_iff_nonempty.2 h.pair.pos) ((Four.kZero_le h.pair).trans_eq rank)
  have eight : (splitCall q (denominator q.S q.L q.N) x).1.rank = 8 * q.r := card_oct.trans (congrArg _ rank)
  refine .step_bind <| .step_bind <| .step_bind <| .bind
    (.subst (ans := ⊤) (ok := (· = _)) (fun _ _ _ => trivial) (asks_repeated (.ask rfl)) ?_) fun _ _ => .step
  rintro _ rfl
  exact .ask (S := Dec) ⟨⟨(out_inl.1 o hin x rfl).validTwo, q.r, eight, hk,
    congrArg (fun n : ℕ => (96 * n : ℚ) ^ 4) rank⟩, eight, rfl⟩

theorem events_summands (q : PairQuery) (𝓛 : Laws Dec) : (summands q).wp (𝓛.fn 1) 1 0 ≤ summandsEvents q := by
  rw [summandsEvents, Nat.cast_add, add_comm, summands, bind_eq, wp_bind, wp_step, bind_eq, wp_bind, wp_step,
    bind_eq, wp_bind]
  refine (wp_le_add (g := 0) (𝓛.good_top 1) ?_).trans
    (add_le_add_right ((wp_inl _).trans_le ((events_ask (L := fun q => 𝓛 (.inl q)) _).trans_eq Nat.cast_one.symm)) _)
  rintro (_ | x) -
  · exact zero_le
  · refine (wp_inr _).trans_le ((events_repeated (L := fun q => 𝓛 (.inr q)) (events_ask ..)).trans_eq ?_)
    simp

section
variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)]
  [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] {S : ∀ i, Matrix (ι i) (ι i) ℚ} {L N : ∀ i, Submodule ℤ (ι i → ℚ)}

/-- `a` is a product of `r²` denominators of products of basis vectors. -/
private theorem poly_denominator (hS : Poly Γ S) (hL : Poly Γ L) (hN : Poly Γ N) (h : ∀ i, IsPair (S i) (N i) (L i)) :
    Poly Γ fun i => denominator (S i) (L i) (N i) := by
  have hι := hS.enum_of_matrix.card_bd
  have basis {X : ∀ i, Submodule ℤ (ι i → ℚ)} (hX : Poly Γ X) (lat : ∀ i, (X i).IsLattice ℚ) :
      Low Γ fun i => of (zBasis (X i)) := ⟨_, by poly, fun i => (near_std (X i)).ht_zBasis⟩
  have right := (Low.of_poly hS).mul (basis hN (h · |>.latN)).transpose hι
  obtain ⟨m, hm, ht⟩ := (basis hL (h · |>.latL)).mul right hι
  refine .resize_small (by poly [denominator]) (.nat_le_two_pow (hm.mul hS.leafCount)) fun i => ?_
  have := (h i).latL
  have := (h i).latN
  calc denominator (S i) (L i) (N i) ≤ ((2 ^ m i) ^ Fintype.card (ι i)) ^ Fintype.card (ι i) := by
        refine (Finset.prod_le_pow_card _ _ _ fun j _ => Finset.prod_le_pow_card _ _ _ fun k _ =>
          (ht i).den_le j k).trans_eq ?_
        simp [Submodule.IsLattice.finrank_of_pi ℚ]
    _ ≤ 2 ^ (m i * leafCount (S i)) := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Enumeration.card_eq (ι i) ▸ card_mul_card_le (S i)))

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enc.Injective (ι i)] in
private theorem poly_smul {a : Γ.ι → ℕ} (ha : Poly Γ a) (hS : Poly Γ S) : Poly Γ fun i => (a i : ℚ) • S i := by
  poly

private theorem ht_eight {ι : Type} {X : Matrix ι ι ℚ} {m : ℕ} (h : Ht m X) : Ht m (eight X) :=
  (HtOn.or_one_or_zero h).ht fun j k => ⟨X j.2 k.2, ⟨j.2, k.2, rfl⟩, entry_eight X j k⟩

/-- The operators of `Ω^♮` have the entries `0` and `1`. -/
private theorem htOn_units {ι : Type} [Fintype ι] [DecidableEq ι] :
    HtOn 0 fun x => ∃ ω, (endStr (unitLists ι)).IsOp ω ∧ ∃ j k, x = ω j k := by
  refine (HtOn.or_one_or_zero .one).mono ?_
  rintro _ ⟨ω, hω, j, k, rfl⟩
  obtain ⟨a, b, e⟩ := mem_unitLists.1 hω
  exact ⟨_, rfl, .inr (Finset.singleton_injective e ▸ entry_unit ..)⟩

private theorem poly_back {P : ∀ i, Submodule ℤ (Oct × ι i → ℚ)} (hι : PolyEnum Γ ι) (hL : Poly Γ L) (hP : Poly Γ P)
    (h : ∀ i, (L i).FG) (h' : ∀ i, (P i).FG) : Poly Γ fun i => back (L i) (P i) := by
  have hι' := PolyEnum.prod (J := fun _ => Oct) .const hι
  exact Poly.zinf_comap hL hP (by poly) h h'

variable {a : Γ.ι → ℕ} (ha : Poly Γ a) (hS : Poly Γ S) (hL : Poly Γ L) (hN : Poly Γ N)
include ha hS hL hN

omit [∀ i, Enc.Injective (ι i)] in
/-- `J` and `J^♯` are near the integer vectors; the factor `a` adds its length to the heights of the form and of its
inverse. -/
private theorem exists_near {Q : Γ.ι → Matrix (Fin 4) (Fin 4) ℤ} (h : ∀ i, IsHull ((a i : ℚ) • S i) (N i) (L i) (Q i)) :
    ∃ b, PBd Γ b ∧ ∀ i, ZNear (b i) (hull ((a i : ℚ) • S i) (L i) (N i) (Q i)) (integerVectors _) ∧
      ZNear (b i) (Pair.sharp (eight ((a i : ℚ) • S i)) (hull ((a i : ℚ) • S i) (L i) (N i) (Q i))) (integerVectors _) ∧
      Ht (b i) (eight ((a i : ℚ) • S i))⁻¹ := by
  have unit i : IsUnit ((a i : ℚ) • S i).det := (h i).pair.posDef.isUnit_det
  have form i := (Ht.of_leafCount (S i)).smul (a i : ℚ)
  have inv i : Ht (leafCount (a i : ℚ)⁻¹ + 4 * leafCount (S i)) ((a i : ℚ) • S i)⁻¹ := by
    have pos := (h i).pair.pos
    have parts : (a i : ℚ) ≠ 0 ∧ (S i).det ≠ 0 := by simpa [Fintype.card_ne_zero] using (unit i).ne_zero
    have scaled : ((a i : ℚ) • S i)⁻¹ = (a i : ℚ)⁻¹ • (S i)⁻¹ :=
      inv_eq_right_inv (by simp [smul_smul, parts.1, mul_nonsing_inv _ parts.2.isUnit])
    exact scaled ▸ (Ht.inv_of_leafCount (S i)).smul _
  have inv' i := eight_inv (h i).pair.posDef
  have near i := near_hull_of_ht (Q := Q i) (h i).pair (inv i) (form i)
  exact ⟨_, by poly, fun i => ⟨(near i).mono (Nat.le_add_right ..), (near i).sharp.trans
    (near_sharp_std (h i).isPair.posDef (inv' i ▸ ht_eight (inv i)) (ht_eight (form i))),
    inv' i ▸ (ht_eight (inv i)).mono (by omega)⟩⟩

variable {x : ∀ i, HullOut (ι i)} (hx : Poly Γ x) (h : ∀ i, HullOk ((a i : ℚ) • S i) (L i) (N i) (x i))
include h

include hx in
/-- `J`, from its basis. -/
private theorem poly_spanned : Poly Γ fun i => Submodule.span ℤ (Set.range (x i).2.1) :=
  have ⟨_, hb, near⟩ := exists_near ha hS hL hN (h · |>.isHull)
  (Poly.zspan_range (.pi_zero (poly_eight hS).enum_of_matrix (.const 0)) hx.snd.fst).resize_small
    (small_near_std (poly_eight hS) hb) fun i =>
      (h i).basis.spannedLattice_eq.symm.subst (motive := (ZNear _ · _)) (near i).1

variable (h8 : Poly Γ fun i => eight ((a i : ℚ) • S i)) (hJ : Poly Γ fun i => Submodule.span ℤ (Set.range (x i).2.1))
include h8 hJ

/-- `J^♯`, from `J`. -/
private theorem poly_dual : Poly Γ fun i => Pair.sharp (eight ((a i : ℚ) • S i)) (.span ℤ (Set.range (x i).2.1)) := by
  simp only [fun i => (h i).basis.spannedLattice_eq] at hJ ⊢
  have pair i := (h i).isHull.isPair
  obtain ⟨b, hb, near⟩ := exists_near ha hS hL hN (h · |>.isHull)
  exact (poly_sharp h8 hJ (pair · |>.posDef) (pair · |>.latN)).resize_small
    (small_near_std (poly_eight hS) hb) (near · |>.2.1)

include hx in
private theorem poly_hullQuery
    (hJ' : Poly Γ fun i => Pair.sharp (eight ((a i : ℚ) • S i)) (.span ℤ (Set.range (x i).2.1))) :
    Poly Γ fun i => hullQuery ((a i : ℚ) • S i) (.span ℤ (Set.range (x i).2.1)) (x i) := by
  simp only [fun i => (h i).basis.spannedLattice_eq] at hJ hJ' ⊢
  have hΩ := poly_unitLists hS
  have hι := hS.enum_of_matrix
  have h0 := poly_zero_like (poly_eight hS)
  have pair i := (h i).isHull.isPair
  obtain ⟨b, hb, near⟩ := exists_near ha hS hL hN (h · |>.isHull)
  have ring := (poly_zsmul (.const 2) (by poly) (pair · |>.fg_rr)).resize_small
      (small_near_rr h0 ((PBd.const 1).add (hb.add hb)) (.const 0) fun _ => htOn_units) fun i =>
      (ZNear.of_two_le le_rfl (Submodule.smul_le_self_of_tower ..)).trans ((near i).2.1.rr (near i).1 _)
  have hR := (Poly.const (96 : ℚ)).rat_mul hι.card.toPoly.rat_natCast
  have square : PolyU Γ fun i => Fintype.card (ι i) ^ 2 := (Poly.un_pow hι.card 2).resize_small (.un hS.leafCount)
    fun i => by simpa [sq, Enumeration.card_eq] using card_mul_card_le (S i)
  have rank := h0.enum_of_matrix.enumCard
  have short i k := ((h i).short k).trans ((le_abs_self _).trans (rat_abs_le_of_leafCount le_rfl))
  have low : Low Γ fun i => of (x i).2.2 := ⟨_, hb.add (hb.add (hR.rat_pow (Poly.un_const 2)).leafCount), fun i =>
    ht_of_quad_le (pair i).posDef (near i).2.1 (near i).2.2 (h i).mem (short i)⟩
  have frame := (low.resize (.const 1) (.fin rank) h0.enum_of_matrix hx.snd.snd.matrix_of
    ((poly_eight hS).leafCount.of_le fun i => by simpa using card_mul_card_le (eight (S i)))).rows
  exact GenQuery.poly_of rank square square .nil (hR.rat_pow (Poly.un_const 2)) (hR.rat_pow (Poly.un_const 4)) h8 hJ' hJ
    hΩ (.cons ring .nil) frame frame (hJ'.rankBasis (.fin rank)) hx.snd.fst

end

derive_poly bd summandsEvents

/-- The calls to the decomposition circuit, and the way back. -/
private theorem feas_back (c : ℕ) {Γ : Ctx} {q : Γ.ι → PairQuery} {a : Γ.ι → ℕ} {x : ∀ i, HullOut (Fin (q i).r)}
    {ans : AllowedAnswers hullSig} (hq : Poly Γ q) (scaled : Poly Γ fun i => (a i : ℚ) • (q i).S)
    (call : PolyT Γ fun i => InterfaceCode.q (S := split2Sig) (splitCall (q i) (a i) (x i)))
    (ok : ∀ i, HullOk ((a i : ℚ) • (q i).S) (q i).L (q i).N (x i)) :
    Feas Γ (fun _ => ans.add (split2Task.small c)) fun i =>
      (repeated [31, 2, 2, 6] ((q i).ε / 2) longer (ask (S := split2Sig) (splitCall (q i) (a i) (x i)))).inr.bind
        fun l => .step [31, 2, 2, 7] (l.map (back (q i).L)) := by
  have hL := PairQuery.poly_L hq
  have fg i := (ok i).isHull.pair.latL.fg
  have hι := (PairQuery.poly_S hq).enum_of_matrix
  have longest := feas_longest (line := [31, 2, 2, 6]) ((PairQuery.poly_ε hq).rat_div (.const 2))
    (Task.feas_ask (T := split2Task) (c := c) (q := fun i => splitCall (q i) (a i) (x i)) call fun i => (ok i).validTwo)
  have split i l (out : (repeated [31, 2, 2, 6] ((q i).ε / 2) longer
      (ask (S := split2Sig) (splitCall (q i) (a i) (x i)))).inr.Out
      (ans.add (split2Task.small c)) l) :=
    sure_longest (split2Task.sure_ask (q := splitCall (q i) (a i) (x i)) (ok i).validTwo) l
      ((out_inr.1 out).mono fun _ _ => Task.ans_of_small)
  refine .bind (.inr longest) (.step _ (.resize_small
    (Poly.var.list_map (poly_back hι.weaken⁺ hL.weaken⁺ .var (fun _ => fg _) ?_))
    (small_splitOk (Ω := fun _ => []) scaled hL.leafCount (ok · |>.isHull.pair)).weaken fun ⟨i, l, out⟩ =>
      splitOk_back (ok i).isHull (ok i).basis.spannedLattice_eq (split i l out)))
  rintro ⟨⟨i, l, out⟩, P, hP⟩
  obtain ⟨ps, -, -, rfl⟩ := split i l out
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hP
  exact (ok i).validTwo.pair.latL.fg.map _

/-- The lines after the algorithm of Proposition 39.3 has returned `x`. -/
private theorem feas_found (c : ℕ) {Γ : Ctx} {q : Γ.ι → PairQuery} {a : Γ.ι → ℕ} {x : ∀ i, HullOut (Fin (q i).r)}
    {ans : AllowedAnswers hullSig} (hq : Poly Γ q) (ha : Poly Γ a) (scaled : Poly Γ fun i => (a i : ℚ) • (q i).S)
    (hx : Poly Γ x) (hk : PolyU Γ fun i => kOf (q i).L (q i).N)
    (ok : ∀ i, HullOk ((a i : ℚ) • (q i).S) (q i).L (q i).N (x i)) :
    Feas Γ (fun _ => ans.add (split2Task.small c)) fun i =>
      (Alg.step [31, 2, 2, 3] (Submodule.span ℤ (Set.range (x i).2.1))).bind fun J =>
      (Alg.step [31, 2, 2, 4] (Pair.sharp (eight ((a i : ℚ) • (q i).S)) J)).bind fun J' =>
      (Alg.step [31, 2, 2, 5]
        (splitQuery ((a i : ℚ) • (q i).S) J J' (x i).2.1 (x i).2.2, UnaryNumber.mk (kOf (q i).L (q i).N))).bind fun y =>
      (repeated [31, 2, 2, 6] ((q i).ε / 2) longer
        (ask (S := split2Sig) (y.1.call (octIx (.fin (q i).r)), y.2.n))).inr.bind
        fun l => .step [31, 2, 2, 7] (l.map (back (q i).L)) := by
  have form := poly_eight scaled
  have hS := PairQuery.poly_S hq
  have hL := PairQuery.poly_L hq
  have hN := PairQuery.poly_N hq
  keep lattice := poly_spanned ha hS hL hN hx ok
  keep dual := poly_dual ha hS hL hN ok form lattice
  keep split := (poly_hullQuery ha hS hL hN hx ok form lattice dual).mk hk
  exact feas_back c hq scaled split ok

/-- The length of the call to Proposition 39.3. -/
theorem pbd_hullCall {Γ : Ctx} {q : Γ.ι → PairQuery} (hq : Poly Γ q) (valid : ∀ i, (q i).Valid) :
    PBd Γ fun i => leafCount (hullCall (q i) (scaledForm (q i))) :=
  have hS := PairQuery.poly_S hq
  have hL := PairQuery.poly_L hq
  have hN := PairQuery.poly_N hq
  (HullQuery.poly_of (x := fun i => hullCall (q i) _) (by poly [poly_smul, poly_denominator]) hL hN
    (by poly)).leafCount

set_option linter.auxLemma false in
theorem feas_summands (c c' : ℕ) {Γ : Ctx} {q : Γ.ι → PairQuery} (hq : Poly Γ q) (valid : ∀ i, (q i).Valid)
    (hk : PolyU Γ fun i => kOf (q i).L (q i).N) :
    Feas Γ (fun _ => (hullTask.small c).add (split2Task.small c')) fun i => summands (q i) := by
  have hull i : hullTask.Valid (hullCall (q i) _) := hullIn (valid i).pair (valid i).eps
  delta summands summands.match_1
  simp only [Alg.bind_eq]
  keep ha := poly_denominator (PairQuery.poly_S hq) (PairQuery.poly_L hq) (PairQuery.poly_N hq) (valid · |>.pair)
  keep scaled := poly_smul ha (PairQuery.poly_S hq)
  have call := HullQuery.poly_of (x := fun i => hullCall (q i) _) scaled (PairQuery.poly_L hq) (PairQuery.poly_N hq)
    ((PairQuery.poly_ε hq).rat_div (.const 2))
  refine .bind (.inl (Task.feas_ask (T := hullTask) (q := fun i => hullCall (q i) _) call hull))
    (.optionCases .var (.pure .nil) ?_)
  exact feas_found c' hq.weaken⁺ ha.weaken⁺ scaled.weaken⁺ .var hk.weaken⁺
    fun p => (out_inl.1 p.1.2.2 (hull _)).1 _ p.2.2

/-- `T₁(a r, β^c) ≤ T₁(r, β)` with a larger constant, for `a ≤ 16`. -/
theorem T_eight_le (C c : ℕ) {a r β : ℕ} (hr : 1 ≤ r) (hβ : 2 ≤ β) (le : r ≤ β) (ha : 1 ≤ a) (ha' : a ≤ 16) :
    Iso.T C 1 (a * r) (β ^ c) ≤ Iso.T (c * C + 48) 1 r β := by
  simp only [Iso.T, one_ne_zero, ite_false, one_mul]
  logs

private theorem valid_std {q : GramQuery} (h : q.Valid) : summandsTask.Valid
    ⟨q.m, q.G, integerVectors _, integerVectors _, q.ε⟩ :=
  ⟨⟨h.posDef, inferInstance, inferInstance, le_rfl, Fin.pos_iff_nonempty.1 h.pos⟩, h.eps⟩

/-- Theorem 31.1: the output. -/
theorem implements_decompose : blocksTask.Implements summandsTask.ans summandsTask.laws decompose := by
  refine ⟨fun q h => .step_bind fun _ ⟨l, hl, e⟩ => out_step.1 e ▸ blocksOf_ok h.posDef (hl (valid_std h)),
    fun q h => ?_⟩
  refine (prob_mono (t := ask (S := summandsSig)
    ⟨q.m, q.G, integerVectors _, integerVectors _, q.ε⟩) fun l hl => mt fun all => ?_).trans
    (Task.prob_ask (valid_std h))
  have ok := Task.ans_of_laws hl (valid_std h)
  have good := blocksOf_good h.posDef ok all
  exact ⟨good, good.signed (blocksOf_ok h.posDef ok)⟩

/-- For `N = L` we have `k = m`. -/
theorem kOf_self {ι : Type} [Fintype ι] [Nonempty ι] (L : Submodule ℤ (ι → ℚ)) [L.IsLattice ℚ] :
    kOf L L = Fintype.card ι := by
  rw [kOf, sup_eq_left.2 (Submodule.smul_le_self_of_tower _ L), dimTwo,
    relIndex_two_smul (Submodule.IsLattice.fg (A := ℚ)), Nat.log_pow one_lt_two, Submodule.IsLattice.finrank_of_pi ℚ,
    max_eq_right Fintype.card_pos]

theorem asks_decompose {q : GramQuery} (h : q.Valid) :
    (decompose q).Asks ⊤ fun p => p.Valid ∧ p.r = q.m ∧ kOf p.L p.N = q.m := by
  have := Fin.pos_iff_nonempty.1 h.pos
  exact .step_bind (.bind (.ask ⟨valid_std h, rfl, (kOf_self _).trans (Fintype.card_fin _)⟩) fun _ _ => .step)

theorem events_decompose (q : GramQuery) (𝓛 : Laws summandsSig) : (decompose q).wp (𝓛.fn 1) 1 0 ≤ 1 := by
  exact (Laws.fn_le_const (L := 𝓛) (p := 1) (x := 0) fun _ _ => le_rfl).trans_eq (add_zero _)

@[poly]
theorem feas_decompose (c : ℕ) {Γ : Ctx} {q : Γ.ι → GramQuery} (hq : Poly Γ q) (valid : ∀ i, (q i).Valid) :
    Feas Γ (fun _ => summandsTask.small c) fun i => decompose (q i) := by
  have hm := GramQuery.polyU_m hq
  have hG := GramQuery.poly_G hq
  have hs := poly_std_like hG
  exact .step_share hs fun hs => .bind (Task.feas_ask
    (PairQuery.poly_of hm.weaken hG.weaken hs hs (GramQuery.poly_ε hq).weaken) fun _ => valid_std (valid _))
    (.step _ (Poly.blocksOf hG.weaken⁺ .var (fun _ => (valid _).posDef) fun p => (p.2.2 (valid_std (valid _))).1))

end QL.Eight
