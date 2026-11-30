/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Twostep.Enumerate
public import QL.P01.Twostep.Basic
public import QL.P01.Pair.Poly
import QL.P01.Twostep.BWGroup
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.P01.Pair.Integral
import QL.P01.Twostep.BarnesWall
import QL.P01.Twostep.Order
import QL.P01.Adjoint.Decomposition.PairPolyRing
import QL.P01.Pair.PolyReduced
import QL.P01.Sharp.Circuit.Bridge

/-! # Theorems 41.3 and 31.7, Remark 41.7: outputs, probabilities, calls, time -/

public section

namespace QL.Pair

open Matrix Alg
open scoped Pointwise

/-! ## Theorem 41.3 (a) -/

private theorem TwQuery.Valid.isPair {q : TwQuery} (hq : q.Valid) : IsPair (ratM q.G) (integerVectors _) q.L :=
  ⟨hq.form.map_intCast, inferInstance, hq.lat, std_le_sharp.trans hq.le, ⟨⟨0, hq.pos⟩⟩⟩

/-- The call to the algorithm of Theorem 31.4 is valid, with `R ≤ 144 n²`, `D = n²` and `f = 3`. -/
theorem TwQuery.Valid.call {q : TwQuery} (hq : q.Valid) {W} (hW : IsShortDual q.G W ((12 * q.m) ^ 2)) :
    (q.call W).Valid ∧ (q.call W).R ≤ 144 * q.m ^ 2 ∧ Module.finrank ℤ
    (rr q.L (integerVectors _) (endStr [])) = q.m ^ 2 ∧
      IsNil (rr q.L (integerVectors _) (endStr [])) (q.call W).q 3 := by
  have hp := hq.isPair
  have := hq.lat
  have nil : IsNil (rr q.L (integerVectors _) (endStr [])) (q.call W).q 3 := rr_nil (L := q.L) ▸ (twostep_ring hp).nil
  have fr : IsFrame (ratM q.G) (sharp (ratM q.G) (integerVectors _)) (q.call W).v (gsNormSq (ratM q.G) (q.call W).v) :=
    { (hW.isGsDual hq.form).isFrame hq.form with short i := Rat.cast_le.2 (le_gsNormSq i) }
  refine ⟨⟨⟨⟨hp, hq.eps.half⟩, ⟨fr.card, fun i => hq.le (fr.mem i), fr.indep, fr.short⟩, fr,
    isBasis_rankBasis (L := q.L) fr.card, isBasis_one⟩, fun _ h => (nomatch h), 3, nil⟩, ?_,
    by rw [endStr, List.map_nil, rr_nil, finrank_nn, Fintype.card_fin], nil⟩
  have short : gsNormSq (ratM q.G) (q.call W).v ≤ (12 * q.m) ^ 2 := gsNormSq_le_iff.2 ⟨by positivity, fun i =>
    (quad_gs_le hq.form.map_intCast _ i).trans ((hq.form.bilin_ofDual _ _).trans_le (hW.short i))⟩
  have pos : (1 : ℚ) ≤ q.m := Nat.one_le_cast.2 hq.pos
  have product : (q.call W).RSq ≤ (144 * q.m ^ 2) ^ 2 :=
    max_le (one_le_pow₀ (by nlinarith)) ((mul_le_mul short short gsNormSq_nonneg (by positivity)).trans_eq (by ring))
  exact Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast product⟩

/-- Theorem 41.3 (a): outputs and probability. -/
theorem implements_twGens :
    twTask.Implements (dualTask.ans.add groupsTask.ans) (dualTask.laws.add groupsTask.laws) twGens := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  all_goals have hd : dualTask.Valid ⟨q.m, q.G, q.ε / 2⟩ := ⟨hq.pos, hq.form, hq.eps.half⟩
  · rintro l ⟨_ | W, h, h'⟩
    · cases h'; exact fun _ h => nomatch h
    · exact (congrArg (AllIn l) (twostep_ring hq.isPair).eq).mpr (out_step_bind.1 h' (hq.call (h hd W rfl)).1)
  · refine (prob_bind_le (prob_ask_le fun _ h => (h hd).2) ?_).trans_eq hq.eps.ofReal_half
    rintro (_ | W) h h'
    · exact (h' fun h => h rfl).elim
    · refine prob_ask_le fun _ h =>
        le_trans (le_of_eq ?_) (h (hq.call (Task.ans_of_laws (T := dualTask) ‹_› hd W rfl)).1).2
      simp only [twTask, TwQuery.group, (twostep_ring hq.isPair).eq]; rfl

theorem asks_twGens {q : TwQuery} (hq : q.Valid) : (twGens q).Asks (dualTask.ans.add groupsTask.ans)
    (Sum.rec (fun d : FormQuery => d = ⟨q.m, q.G, q.ε / 2⟩ ∧ d.Valid)
      fun g : GroupQuery => ∃ W, IsShortDual q.G W ((12 * q.m) ^ 2) ∧ g = q.call W) := by
  have hd : dualTask.Valid ⟨q.m, q.G, q.ε / 2⟩ := ⟨hq.pos, hq.form, hq.eps.half⟩
  refine .bind (.ask ⟨rfl, hd⟩) ?_
  rintro (_ | W) h
  exacts [.pure, .step_bind (.ask ⟨W, h hd W rfl, rfl⟩)]

/-! ## Theorem 41.3 (b) -/

theorem IsomQuery.Valid.first {q : IsomQuery} (hq : q.Valid) : q.first.Valid ∧ q.second.Valid :=
  ⟨⟨⟨hq.pos, hq.form, hq.eps.half⟩, hq.two, hq.lat, hq.le⟩, ⟨hq.pos, hq.form', hq.eps.half⟩, hq.two, hq.lat', hq.le'⟩

/-- Proof of 41.3 (b): `P` has order `2n²`, and `P/{±1} ≅ 𝔽₂^t` with `t = 2 lg n`. -/
private theorem TwQuery.Valid.order {q : TwQuery} (hq : q.Valid) (irr : AbsIrr q.group) :
    Nat.card q.group = 2 * q.m ^ 2 ∧ 2 ^ (2 * q.m.log2) = q.m ^ 2 ∧ -1 ∈ q.group ∧
      ∃ cls : q.group →* Multiplicative (Fin (2 * q.m.log2) → ZMod 2), Function.Surjective cls ∧
        ∀ z, cls z = 1 ↔ z.1 = 1 ∨ z.1 = -1 := by
  have two : 2 ≤ Fintype.card (Fin q.m) := by simpa using hq.two
  have order := twostep_order hq.isPair two irr
  obtain ⟨t, rank, ⟨e⟩⟩ := quotient_center_Tw hq.isPair two irr
  rw [Fintype.card_fin] at rank
  obtain rfl := eq_two_mul_log2 rank
  unfold TwQuery.group
  exact ⟨order.card.trans (by simp), rank, order.neg_one_mem, e.toMonoidHom.comp (QuotientGroup.mk' _),
    e.surjective.comp (QuotientGroup.mk'_surjective _),
    fun z => (e.map_eq_one_iff.trans (QuotientGroup.eq_one_iff z)).trans order.mem_center⟩

/-- The number of families, for the rank of `X`. -/
theorem TwQuery.Valid.families {q : TwQuery} (hq : q.Valid) (irr : AbsIrr q.group) :
    (((2 * q.m ^ 2) ^ (2 * q.m.log2) : ℕ) : ℝ) = (q.m : ℝ) ^ (4 * Real.logb 2 q.m + 2) :=
  count_families (hq.order irr).2.1

/-- The generators that are returned are invertible and generate a finite group. -/
private theorem TwQuery.Valid.units {q : TwQuery} (hq : q.Valid) {l : List (Matrix (Fin q.m) (Fin q.m) ℚ)}
    (hl : AllIn l q.group) : (∀ x ∈ l, IsUnit x) ∧ Finite (gen l) :=
  have : Finite q.group := (twostep_ring hq.isPair).finite
  ⟨fun x hx => have ⟨g, _, e⟩ := hl x hx; ⟨g, e⟩, .of_injective _ (Subgroup.inclusion_injective (gen_le hl))⟩

theorem IsomQuery.Valid.card_gen_le {q : IsomQuery} (hq : q.Valid) {l : List (Matrix (Fin q.m) (Fin q.m) ℚ)}
    (hl : AllIn l q.group) : Finite q.group ∧ Nat.card (gen l) ≤ 2 * q.m ^ 2 :=
  have : Finite q.group := (twostep_ring hq.toTw.isPair).finite
  ⟨this, (Subgroup.card_le_of_le (gen_le hl)).trans_eq (hq.toTw.order hq.irr).1⟩

section
variable [elements : ∀ n, (elementsTask n).Method] [upTo : ∀ n, (elementsUpToTask n).Method]
  [basis : ∀ n, (classBasisTask n).Method] {q : IsomQuery}
  {l l' : List (Matrix (Fin q.m) (Fin q.m) ℚ)}

theorem asks_plan (q : IsomQuery) {ans} : (plan q).Asks ans fun t => t = q.first ∨ t = q.second := by
  refine .bind (.ask (.inl rfl)) fun _ _ => .bind (.ask (.inr rfl)) fun _ _ => .step_bind (.step_bind (.step_bind ?_))
  split_ifs
  · exact .pure
  refine .step_bind ?_
  split_ifs
  exacts [.pure, .step_bind .pure]

theorem events_plan (q : IsomQuery) (L : Laws twSig) : (plan q).wp (L.fn 1) 1 0 ≤ 2 :=
  (Laws.fn_le_const (S := twSig) fun _ _ => Laws.fn_le_const (S := twSig) (x := 0) fun _ _ => by simp).trans_eq
    (by norm_num)

variable (hq : q.Valid)
include hq

omit upTo in
/-- If `2n²` elements of `P` are found, they are all, and the classes of the chosen ones form a basis of `P/{±1}`. -/
private theorem IsomQuery.Valid.chosen (hl : AllIn l q.group) (h : ¬((elementsTask q.m).run l).length < 2 * q.m ^ 2) :
    let g := (classBasisTask q.m).run ((elementsTask q.m).run l, 2 * q.m.log2)
    AllIn g q.group ∧ g.length = 2 * q.m.log2 ∧ gen (-1 :: g) = q.group := by
  obtain ⟨card, -, neg, quotient⟩ := hq.toTw.order hq.irr
  have : Finite q.group := (hq.card_gen_le hl).1
  have units := hq.toTw.units hl
  have := units.2
  obtain ⟨nodup, members⟩ := (elements q.m).spec l units
  have few := length_le_order (H := gen l) nodup fun x => (members x).1
  have whole : gen l = q.group :=
    Subgroup.eq_of_le_of_card_ge (gen_le hl) (card.trans_le ((not_lt.1 h).trans few))
  rw [whole] at members
  have listed : gen ((elementsTask q.m).run l) = q.group := le_antisymm (gen_le fun x => (members x).1)
    fun g hg => Subgroup.subset_closure ((members _).2 ⟨g, hg, rfl⟩)
  obtain ⟨sub, len, gens⟩ := (basis q.m).spec ((elementsTask q.m).run l, 2 * q.m.log2)
    (by rw [classBasisTask]; dsimp only; rw [listed]; exact ⟨nodup, members, neg, quotient⟩)
  exact ⟨fun x hx => (members x).1 (sub hx), len, gens.trans listed⟩

/-- The plan consists of `t = 2 lg n` elements of `P` and at most `2n²` elements of `P'`. -/
theorem IsomQuery.Valid.members : (plan q).Sure twTask.ans fun h => ∀ p ∈ h,
    (p.1.length = 2 * q.m.log2 ∧ AllIn p.1 q.group) ∧ p.2.length ≤ 2 * q.m ^ 2 ∧ AllIn p.2 q.second.group := by
  refine .bind (Task.sure_ask hq.first.1) fun l hl => .bind (Task.sure_ask hq.first.2) fun l' hl' =>
    .step_bind (.step_bind (.step_bind ?_))
  split_ifs with few
  · exact .pure nofun
  refine .step_bind ?_
  split_ifs with many
  · exact .pure nofun
  obtain ⟨mem, len, -⟩ := hq.chosen hl (mt decide_eq_true few)
  obtain ⟨-, found, -⟩ := (upTo q.m).spec (l', 2 * q.m ^ 2) (hq.first.2.units hl')
  refine .step_bind (.pure ?_)
  rintro _ ⟨⟩
  exact ⟨⟨len, mem⟩, not_lt.1 (mt decide_eq_true many), fun x hx => (found x hx).imp fun _ h => ⟨gen_le hl' h.1, h.2⟩⟩

/-- Proof of 41.3 (b): there are at most `(2n²)^t` families. -/
theorem IsomQuery.Valid.count : (plan q).Sure twTask.ans (·.families ≤ (2 * q.m ^ 2) ^ (2 * q.m.log2)) := by
  rintro (_ | p) out
  · exact Nat.zero_le _
  · obtain ⟨⟨len, -⟩, few, -⟩ := hq.members _ out p rfl
    exact (congrArg _ len).trans_le (Nat.pow_le_pow_left few _)

variable [∀ n, (spanningTask n).Method]

/-- With generators of both groups all isometries are found. -/
private theorem IsomQuery.Valid.found (hl : AllIn l q.group) (gl : Generates l q.group)
    (hl' : AllIn l' q.second.group) (gl' : Generates l' q.second.group) {φ} (hφ : q.Wanted φ) :
    let P := (elementsTask q.m).run l
    let P' := (elementsUpToTask q.m).run (l', 2 * q.m ^ 2)
    let h : Plan q.m := some ((classBasisTask q.m).run (P, 2 * q.m.log2), P')
    ¬P.length < 2 * q.m ^ 2 ∧ ¬2 * q.m ^ 2 < P'.length ∧
      ∃ j < h.families, (q.retain h j).Sure twTask.laws.ans (φ ∈ ·) := by
  intro P P' h
  replace gl : gen l = q.group := SetLike.coe_injective gl
  replace gl' : gen l' = _ := SetLike.coe_injective gl'
  have card := (hq.toTw.order hq.irr).1
  obtain ⟨ψ, e, e'⟩ := hφ.1.exists_inv hq.form.map_intCast
  have hL : IsIsometry (ratM q.G) q.L (ratM q.G') q.L' φ := ⟨hφ.1.form, hφ.2⟩
  have card' : Nat.card (gen l') = 2 * q.m ^ 2 := by
    rw [gl', ← card, TwQuery.group]
    exact map_conj_Tw hL hφ.1.onto e e' ▸ Subgroup.card_map_of_injective (conj φ ψ e e').injective
  obtain ⟨nodup, members⟩ := (elements q.m).spec l (hq.toTw.units hl)
  have many : ¬P.length < 2 * q.m ^ 2 :=
    not_lt.2 ((gl ▸ card).ge.trans (order_le_length nodup fun g hg => (members _).2 ⟨g, hg, rfl⟩))
  have units' := hq.first.2.units hl'
  have := units'.2
  obtain ⟨nodup', members', stop⟩ := (upTo q.m).spec (l', 2 * q.m ^ 2) units'
  have few : P'.length ≤ 2 * q.m ^ 2 := (length_le_order (H := gen l') nodup' members').trans_eq card'
  obtain ⟨ha, -, hg⟩ := hq.chosen hl many
  choose g hg₁ hg₂ using fun i => ha _ (List.get_mem _ i)
  have hs : insert (-1) (Set.range g) =
      {h : GL (Fin q.m) ℚ | h.1 ∈ -1 :: (classBasisTask q.m).run (P, 2 * q.m.log2)} := by
    ext h
    simp only [Set.mem_insert_iff, Set.mem_range, Units.ext_iff, hg₂, Set.mem_ofPred, List.mem_cons]
    exact or_congr .rfl List.mem_iff_get.symm
  obtain ⟨hm, hT⟩ := schur hq.irr (g := g) (hs ▸ hg) hL hφ.1.onto e e'
  obtain ⟨j, hj, ej⟩ := exists_family (P := P') (h := fun i => φ * (g i).1 * ψ) fun i =>
    have ⟨_, mem, e⟩ := hm i; e ▸ stop.resolve_left few.not_gt _ (gl'.ge mem)
  have : Finite (Tw (ratM q.G) q.L (integerVectors _)) := (hq.card_gen_le hl).1
  refine ⟨many, few.not_gt, j, hj, q.sure_mem_retain hq hφ (fun T => .trans ?_ (hT _)) fun T mem ne =>
    injective_of_intertwines hq.irr (hs ▸ hg) ne fun i => hg₂ i ▸ mem i⟩
  rw [Option.getD_some, ej]
  exact forall_congr' fun i => by rw [← hg₂]

private theorem prob_plan : (plan q).prob twTask.laws
    (fun h => ¬∀ φ, q.Wanted φ → ∃ j < h.families, (q.retain h j).Sure twTask.laws.ans (φ ∈ ·)) ≤ .ofReal q.ε := by
  refine (prob_bind_le (Task.prob_ask hq.first.1) fun l hl gl => ?_).trans_eq hq.eps.ofReal_half
  refine (prob_bind_le (Task.prob_ask hq.first.2) fun l' hl' gl' => (prob_eq_zero fun h out => ?_).le).trans_eq
    (add_zero _)
  refine not_not.2 fun φ hφ => ?_
  obtain ⟨many, few, found⟩ := hq.found (Task.ans_of_laws hl hq.first.1) (not_not.1 gl)
    (Task.ans_of_laws hl' hq.first.2) (not_not.1 gl') hφ
  simp only [bind_eq, out_step_bind, many, few, decide_false, Bool.false_eq_true, ite_false] at out
  exact out ▸ found

omit hq in
/-- Theorem 41.3 (b): outputs and probability. -/
theorem implements_twIsoms : twIsomTask.Implements twTask.ans twTask.laws twIsoms := by
  refine ⟨fun q _ => ?_, fun q hq => ?_⟩
  · rintro _ ⟨r, ⟨h, -, hr⟩, rfl⟩ φ hφ
    obtain ⟨l, hl, hφ⟩ := List.mem_flatten.1 hφ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact ((Sure.collect fun _ _ => IsomQuery.sure_retain) r hr).2 j hj |>.1 φ hφ
  · refine (prob_bind_pure _).trans_le ((prob_bind_le (prob_plan hq) fun h _ all => ?_).trans_eq (add_zero _))
    refine (prob_eq_zero ((Sure.collect fun _ _ _ => id).mono fun r ⟨len, hr⟩ => not_not.2 fun φ hφ => ?_)).le
    obtain ⟨j, hj, found⟩ := not_not.1 all φ hφ
    exact List.mem_flatten.2 ⟨_, List.getElem_mem (len ▸ hj), found _ (hr j _)⟩

end

/-! ## Theorem 31.7 (a), (b) -/

section
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {S : Matrix ι ι ℚ}
  {S' : Matrix ι' ι' ℚ} {X : Submodule ℤ (ι → ℚ)} {X' : Submodule ℤ (ι' → ℚ)} (hS : S.PosDef)
include hS

/-- `O^♯(X)` is a normal `2`-subgroup of `O(X)`. -/
theorem normal_Osh [X.IsLattice ℚ] (hX : X ≤ sharp S X) [Nonempty ι] :
    Osh S X ≤ Orth S X ∧ ((Osh S X).subgroupOf (Orth S X)).Normal ∧ Finite (Osh S X) ∧ IsPGroup 2 (Osh S X) :=
  have hp : IsPair S X (sharp S X) := ⟨hS, inferInstance, isLattice_sharp hS, hX, inferInstance⟩
  ⟨fun _ h => (isIsometry_of_mem_Osh hX h).1,
    ⟨fun _ h g => conj_mem_Tw (IsIsometry.sharp hS g.2) g.2.onto g.1.inv_mul g.1.mul_inv h⟩, (twostep_ring hp).finite,
    (twostep_ring hp).isPGroup⟩

/-- `φ O^♯(X) φ⁻¹ = O^♯(X')` for every isometry `φ : X → X'`. -/
theorem map_conj_Osh [X'.IsLattice ℚ] {φ} (hφ : IsIsometry S X S' X' φ) {ψ : Matrix ι ι' ℚ} (e : ψ * φ = 1)
    (e' : φ * ψ = 1) : (Osh S X).map (conj φ ψ e e').toMonoidHom = Osh S' X' :=
  map_conj_Tw (hφ.sharp hS) hφ.onto e e'

end

theorem valid_osh {q : FormQuery} (hq : oshTask.Valid q) : TwQuery.Valid ⟨q, sharp (ratM q.G) (integerVectors _)⟩ :=
  ⟨hq.1, hq.2, isLattice_sharp hq.1.form.map_intCast, le_rfl⟩

theorem implements_oshGens : oshTask.Implements twTask.ans twTask.laws oshGens :=
  ⟨fun _ hq => .step_bind (Task.sure_ask (T := twTask) (valid_osh hq)),
    fun _ hq => Task.prob_ask (T := twTask) (valid_osh hq)⟩

private theorem TwoQuery.Matches.ratM_call {q : TwoQuery} (h : q.Matches) :
    ratM q.call.G' = q.G'.submatrix (Fin.cast h.1) (Fin.cast h.1) := by
  simp only [TwoQuery.call, dite_eq_left h.1]
  exact Matrix.ext fun _ _ => Rat.coe_int_num_of_den_eq_one (h.2 ..)

theorem TwoQuery.Valid.call {q : TwoQuery} (hq : q.Valid) (h : q.Matches) : q.call.Valid :=
  have hG : (ratM q.call.G').PosDef := h.ratM_call.symm.subst (hq.posDef'.submatrix (Fin.cast_injective _))
  ⟨valid_osh ⟨hq.toValid, hq.two⟩, hq.irr, posDef_map_intCast_iff.1 hG, isLattice_sharp hG, le_rfl⟩

/-- Proof of Theorem 31.7: if `X'` is not integral or not of rank `n`, there is no isometry. -/
theorem TwoQuery.Valid.matches {q : TwoQuery} (hq : q.Valid) {φ}
    (hφ : IsIsometry (ratM q.G) (integerVectors _) q.G' (integerVectors _) φ) : q.Matches := by
  obtain ⟨ψ, e, e'⟩ := hφ.exists_inv hq.form.map_intCast
  refine ⟨by simpa using square_of_invertible ψ φ e e', fun i j => ?_⟩
  have hψ := hφ.inv e e'
  obtain ⟨n, hn⟩ := mem_sharp.1 (std_le_sharp (G := q.G) (hψ.mulVec_mem (single_mem_integerVectors i))) _
    (hψ.mulVec_mem (single_mem_integerVectors j))
  rw [hψ.pair_eq] at hn
  rw [show q.G' i j = n by simpa [bilin_apply] using hn, Rat.den_intCast]

theorem TwoQuery.Wanted.matches {q : TwoQuery} (hq : q.Valid) {φ} (hφ : q.Wanted φ) : q.Matches := by
  obtain ⟨⟨m, G, ε⟩, m', G'⟩ := q
  obtain ⟨rfl, hφ⟩ : ∃ h : m = m', _ := hφ
  exact hq.matches hφ

/-- The call asks for the same maps, as every isometry `X → X'` maps `X^♯` onto `X'^♯`. -/
theorem TwoQuery.Valid.wanted_call {q : TwoQuery} (hq : q.Valid) (h : q.Matches) {φ} : q.call.Wanted φ ↔ q.Wanted φ :=
  ⟨fun w => ⟨h.1, h.ratM_call ▸ w.1⟩,
    fun ⟨_, w⟩ => have w := h.ratM_call.symm ▸ w; ⟨w, (w.sharp hq.form.map_intCast).onto⟩⟩

/-! ## Remark 41.7 -/

section
variable {l n : ℕ} {G₁ G₂ : Matrix (Fin n) (Fin n) ℤ} {J₁ J₂ : Matrix (Fin n) (Fin n) ℚ}
  {φ₁ φ₂ : Matrix (Fin n) (BW.Idx l) ℚ} {ε : ℚ}

/-- Corollary 41.6 for `X₁` and `L = ½(1 + 𝖩₁) X₁ = φ₁ L'_l`. -/
private theorem valid_halfTurn (hl : 2 ≤ l) (h₁ : IsIsometry (BW.form l) (BW.lat l) (ratM G₁) (integerVectors _) φ₁)
    (e₁ : J₁ * φ₁ = φ₁ * BW.J l) (hε : SmallEps ε) : let L := act ((1 / 2 : ℚ) • (1 + J₁)) (integerVectors _)
    TwQuery.Valid ⟨⟨n, G₁, ε⟩, L⟩ ∧ AbsIrr (Tw (ratM G₁) L (integerVectors _)) := by
  intro L
  obtain ⟨ψ, e, e'⟩ := h₁.exists_inv BW.posDef_form
  have group := BW.cor_bw hl
  have hL : act φ₁ (BW.lat' l) = L := by
    rw [group.half, ← act_mul, Matrix.mul_smul, Matrix.mul_add, ← e₁, Matrix.mul_one]
    simp only [L, ← h₁.onto, ← act_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul]
  have rank : 2 ^ l = n := by simpa using square_of_invertible _ _ e e'
  have two : 2 ≤ n := rank ▸ hl.trans Nat.lt_two_pow_self.le
  have form : G₁.PosDef := posDef_map_intCast_iff.1 ((h₁.inv e e').form.subst (posDef_conj BW.posDef_form e'))
  refine ⟨⟨⟨one_le_two.trans two, form, hε⟩, two, hL ▸ isLattice_act e', ?_⟩, ?_⟩
  · change sharp (ratM G₁) (integerVectors _) ≤ L
    rw [← hL, ← (h₁.sharp BW.posDef_form).onto]
    exact Submodule.map_mono group.sharp_le
  · rw [← map_conj_Tw ⟨h₁.form, hL⟩ h₁.onto e e']
    exact BW.absIrr_map_conj group.irr e e'

/-- The hypotheses of Theorem 41.3 (b) hold for `L = ½(1 + 𝖩₁) X₁` and `L' = ½(1 + 𝖩₂) X₂`, and
the isometries with `φ 𝖩₁ = 𝖩₂ φ` map `L` onto `L'`. -/
theorem bwodd (hl : 2 ≤ l) (h₁ : IsIsometry (BW.form l) (BW.lat l) (ratM G₁) (integerVectors _) φ₁)
    (e₁ : J₁ * φ₁ = φ₁ * BW.J l)
    (h₂ : IsIsometry (BW.form l) (BW.lat l) (ratM G₂) (integerVectors _) φ₂) (e₂ : J₂ * φ₂ = φ₂ * BW.J l)
    (hε : SmallEps ε) :
    let q : IsomQuery :=
      ⟨⟨⟨n, G₁, ε⟩, act ((1 / 2 : ℚ) • (1 + J₁)) (integerVectors _)⟩, G₂, act ((1 / 2 : ℚ) • (1 + J₂))
        (integerVectors _)⟩
    q.Valid ∧ ∀ φ, IsIsometry (ratM G₁) (integerVectors _) (ratM G₂)
      (integerVectors _) φ → φ * J₁ = J₂ * φ → q.Wanted φ := by
  obtain ⟨first, irr⟩ := valid_halfTurn hl h₁ e₁ hε
  obtain ⟨second, -⟩ := valid_halfTurn hl h₂ e₂ hε
  refine ⟨⟨first, irr, second.form, second.lat, second.le⟩, fun φ hφ e => ⟨hφ, ?_⟩⟩
  conv_rhs => rw [← hφ.onto]
  simp only [← act_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, e]

end

/-! ## The classical steps of the algorithms of Theorems 41.3 and 31.7 take polynomial time -/

variable {Γ : Ctx} {n t : Γ.ι → ℕ} {c : ℕ}

attribute [local poly 1100] Poly.matrix_intCast

private theorem poly_lattice {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} (hG : Poly Γ G) :
    Poly Γ fun i => ℤ^(n i) :=
  (poly_std hG.enum_of_matrix).resize_small (small_near_std hG (.const 0)) fun _ => .refl

private theorem poly_dual {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} (hG : Poly Γ G)
    (form : ∀ i, Matrix.PosDef (G i)) :
    Poly Γ fun i => sharp (ratM (G i)) (integerVectors _) :=
  poly_sharp hG.matrix_intCast (poly_lattice hG) (form · |>.map_intCast) fun _ => inferInstance

/-! ### Theorem 41.3 (a) -/

theorem poly_call {q : Γ.ι → TwQuery} {W} (hq : Poly Γ q) (hW : Poly Γ W) (v : ∀ i, (q i).Valid) :
    Poly Γ fun i => (q i).call (W i) := by
  have hG : Poly Γ fun i => ratM (q i).G := by poly
  have hX := poly_lattice (G := fun i => (q i).G) (by poly)
  have zero := poly_zero_like hG
  have hL := TwQuery.poly_L hq
  have lat i := (v i).lat
  have two i := isLattice_two_smul (lat i)
  have near := small_near hG.enum_of_matrix hL lat (.const 1)
  have down := poly_nn zero hL hX lat fun _ => inferInstance
  have up := poly_nn zero hX ((poly_zsmul (.const 2) hL (lat · |>.fg)).resize_small near fun _ =>
    .of_two_le le_rfl (Submodule.smul_le_self_of_tower ..)) (fun _ => inferInstance) two
  have meet : Poly Γ fun i => qq (q i).L (integerVectors _) := Poly.zinf down up
    (fun i => (@isLattice_nn _ _ _ _ _ (lat i) _).fg) fun i => (@isLattice_nn _ _ _ _ _ _ (two i)).fg
  have ring := meet.resize_small (small_near_nn zero (by poly)) fun i =>
      ((near_std (q i).L).nn .refl).inf (ZNear.refl.nn
        ((ZNear.of_two_le le_rfl (Submodule.smul_le_self_of_tower ..)).trans (near_std (q i).L)))
  have rows : Poly Γ fun i => dualRows (q i).G (W i) := poly_dualRows (by poly) hW
  have hm : PolyU Γ fun i => (q i).m := by poly
  have hε : Poly Γ fun i => (q i).ε / 2 := by poly
  have basis := hL.rankBasis (.fin hm)
  exact GroupQuery.poly_of (FrameQuery.poly_of (PairQuery.poly_of hm hG hL hX hε) rows rows basis
    (Poly.matrix_one (.const (1 : ℚ)) hG.enum_of_matrix).rows) .nil ring

@[poly] theorem feas_twGens {c' : ℕ} {q : Γ.ι → TwQuery} (hq : Poly Γ q) (v : ∀ i, (q i).Valid) :
    Feas Γ (fun _ => (dualTask.small c).add (groupsTask.small c')) fun i => twGens (q i) := by
  have hd : Poly Γ fun i => (⟨(q i).m, (q i).G, (q i).ε / 2⟩ : FormQuery) := by poly
  have vd i : dualTask.Valid ⟨(q i).m, (q i).G, (q i).ε / 2⟩ := ⟨(v i).pos, (v i).form, (v i).eps.half⟩
  refine Feas.bind (.ask ((PolyT.const _).cons hd) (Task.feas_ask (T := dualTask) hd vd).small) ?_
  refine (Feas.optionCases (Γ := Γ.ext _ _) (t := fun _ => .pure [])
    (f := fun p W => (Alg.step [41, 3, 1, 1] ((q p.1).call W)).bind fun _ =>
      ask (S := dualSig ⊞ groupsSig) (.inr ((q p.1).call W))) .var (.pure .nil) ?_).congr
    fun ⟨_, o, _⟩ => by cases o <;> rfl
  refine .step_share (poly_call hq.weaken⁺ .var fun p => v _) fun hc =>
    .ask ((PolyT.const _).cons hc) (Task.feas_ask (T := groupsTask) hc fun p =>
      ((v _).call ((p.1.1.2.2 (vd _)).1 _ p.1.2.2)).1).small

/-! ### Theorem 41.3 (b) -/

@[poly] theorem poly_enumerate {k : Γ.ι → ℕ} {l : ∀ i, List (Matrix (Fin (n i)) (Fin (n i)) ℚ)} (hn : PolyU Γ n)
    (hk : PolyU Γ k) (hl : Poly Γ l) : Poly Γ fun i => enumerate (k i) (l i) := by
  have hι := PolyEnum.fin hn
  refine Poly.iterate_inv (fun i j s => s.length ≤ j + 1 ∧ ∀ x ∈ s, Ht (j * (leafCount (l i) + n i)) x)
    hk (.cons (.matrix_one (.const _) hι) .nil) (fun i => ⟨le_rfl, by simpa using Ht.one⟩) (fun i j _ s ⟨h, h'⟩ => ?_)
    (((Small.ratHt hn.bd hn.bd (hk.bd.mul (hl.leafCount.add hn.bd))).list (hk.bd.add (.const 1))).mono
      fun i s ⟨j, hj, h, h'⟩ => ⟨h.trans (by gcongr), fun x hx => (h' x hx).mono (by gcongr)⟩) (by poly [adjoinNew])
  have old x (hx : x ∈ s) : Ht ((j + 1) * (leafCount (l i) + n i)) x := (h' x hx).mono (by gcongr; omega)
  obtain ⟨e, -⟩ | ⟨_, new, -, e⟩ := adjoinNew_cases (old := fun s x => x ∈ s)
    (cands := fun s => (l i ×ˢ s).map fun p => p.1 * p.2) (L := s) <;> rw [e]
  · exact ⟨h.trans (Nat.le_succ _), old⟩
  · obtain ⟨⟨a, b⟩, hp, rfl⟩ := List.mem_map.1 new
    have ⟨ha, hb⟩ := List.pair_mem_product.1 hp
    refine ⟨by simpa using h, List.forall_mem_append.2 ⟨old, List.forall_mem_singleton.2 ?_⟩⟩
    exact (((Ht.of_leafCount a).mono (leafCount_le_of_mem ha)).mul' (h' b hb)).mono (le_of_eq (by ring))

/-- The group is enumerated anew only when a member is added. -/
@[poly] theorem poly_classBasis {P : ∀ i, List (Matrix (Fin (n i)) (Fin (n i)) ℚ)} (hn : PolyU Γ n) (hP : Poly Γ P) :
    Poly Γ fun i => classBasis (P i) := by
  have chosen : Small Γ (fun i => List (Matrix (Fin (n i)) (Fin (n i)) ℚ)) fun i g => leafCount g ≤ leafCount (P i) :=
    .of_le hP.leafCount fun _ _ => id
  have group : Poly (Γ.ext (fun i => List (Matrix (Fin (n i)) (Fin (n i)) ℚ)) fun i g => leafCount g ≤ leafCount (P i))
      fun p => (p.2.1, enumerate (P p.1).length (-1 :: p.2.1)) := by poly
  replace group := chosen.bind group.small
    (β := fun i => List (Matrix (Fin (n i)) (Fin (n i)) ℚ) × List (Matrix (Fin (n i)) (Fin (n i)) ℚ))
  refine (Poly.foldl_inv (fun i u s => leafCount s.1 ≤ leafCount u ∧ s.2 = enumerate (P i).length (-1 :: s.1)) hP
    (by poly)
    (fun _ => ⟨le_rfl, rfl⟩) (fun i u y _ s _ ⟨short, listed⟩ => ?_)
    (group.mono fun i s ⟨u, first, short, listed⟩ =>
      ⟨s.1, short.trans (leafCount_le_of_sublist first.sublist), Prod.ext rfl listed⟩) (by poly [pickStep])).fst
  have append := leafCount_append u [y]
  unfold pickStep
  split
  · exact ⟨short.trans (leafCount_le_of_sublist (List.sublist_append_left ..)), listed⟩
  · refine ⟨?_, rfl⟩
    simp [leafCount] at *
    omega

@[poly] theorem poly_family {P : ∀ i, List (Matrix (Fin (n i)) (Fin (n i)) ℚ)} {j : Γ.ι → ℕ} (hn : PolyU Γ n)
    (hP : Poly Γ P) (ht : PolyU Γ t) (hj : Poly Γ j) : Poly Γ fun i => family (P i) (t i) (j i) := by poly [family]

@[poly] theorem poly_intertwiners {g h : ∀ i, Fin (t i) → Matrix (Fin (n i)) (Fin (n i)) ℚ} (hn : PolyU Γ n)
    (hg : Poly Γ g) (hh : Poly Γ h) : Poly Γ fun i => intertwiners (g i) (h i) := by
  have hι := PolyEnum.fin hn
  have ht := hg.enum_of_fun
  refine (Poly.ker_mulVecLin (.const 1) (hι.prod hι) (A := fun i => of fun (r : Fin (t i) × Fin (n i) × Fin (n i)) s =>
    (if s.1 = r.2.1 then g i r.1 s.2 r.2.2 else 0) - if s.2 = r.2.2 then h i r.1 r.2.1 s.1 else 0) ?_).congr fun i => ?_
  · poly
  · ext T
    change _ ↔ ∀ j, Matrix.ofPairs T * g i j = h i j * Matrix.ofPairs T
    simp [funext_iff, mulVec, dotProduct, Fintype.sum_prod_type, sub_mul, sub_eq_zero, ← Matrix.ext_iff,
      mul_apply, Matrix.ofPairs, mul_comm]

@[poly] private theorem poly_sqrt {r : Γ.ι → ℚ} (h : Poly Γ r) : Poly Γ fun i => (r i).sqrt :=
  h.rat_num.int_sqrt.rat_mkRat h.rat_den.nat_sqrt

private derive_poly IsomQuery.Wanted given q.Valid

private theorem small_ht {q : Γ.ι → FormQuery} {b : Γ.ι → ℕ} (hq : Poly Γ q) (hb : PBd Γ b) :
    Small Γ (fun i => Matrix (Fin (q i).m) (Fin (q i).m) ℚ) fun i A => Ht (b i) A :=
  (Small.like (FormQuery.poly_G hq) (.rat hb hb)).mono fun _ _ h j k => ⟨h.den_le j k, h.abs_le j k⟩

/-- Lists of at most `2n²` members of `P(L, X)` are short, as the members are isometries of `X`. -/
private theorem small_members {q : Γ.ι → TwQuery} (hq : Poly Γ q) (v : ∀ i, (q i).Valid) :
    Small Γ (fun i => List (Matrix (Fin (q i).m) (Fin (q i).m) ℚ)) fun i l =>
      l.length ≤ 2 * (q i).m ^ 2 ∧ AllIn l (q i).group := by
  have hG : Poly Γ fun i => ratM (q i).G := by poly
  have cells : PBd Γ fun i => 2 * (q i).m ^ 2 := by poly
  refine ((small_ht (TwQuery.poly_toFormQuery hq) ((PBd.const 5).mul hG.leafCount)).list cells).mono fun i l h =>
    ⟨h.1, fun x hx => ?_⟩
  obtain ⟨u, hu, rfl⟩ := h.2 x hx
  obtain ⟨isom, onto, -⟩ := (mem_Tw_iff_trivial (std_le_sharp.trans (v i).le)).1 hu
  exact (IsIsometry.ht ⟨isom.form, onto⟩ (v i).form.map_intCast .refl .refl).mono (by omega)

@[poly] theorem poly_spanning {W : ∀ i, Submodule ℚ (Fin (n i) × Fin (n i) → ℚ)} (hn : PolyU Γ n)
    (hW : Poly Γ W) : Poly Γ fun i => (spanningTask (n i)).run (W i) := by
  change Poly Γ fun i => ∑ k, QL.basisOf (W i) k
  poly

theorem feas_retain {S : Interface} [InterfaceCode S] {ans : AllowedAnswers S} {q : Γ.ι → IsomQuery} {h} {j : Γ.ι → ℕ}
    (hq : Poly Γ q) (hh : Poly Γ h) (hj : Poly Γ j) (v : ∀ i, (q i).Valid) :
    Feas Γ (fun _ => ans) fun i => (q i).retain (h i) (j i) := by
  have bits : PBd Γ fun i => 4 * leafCount (ratM (q i).G') + leafCount (ratM (q i).G) := by poly
  refine .resize_sure (by poly [IsomQuery.retain, IsomQuery.x, quad_apply])
    ((small_ht (q := fun i => (q i).toFormQuery) (by poly) bits).list (.const 2))
    fun i => IsomQuery.sure_retain.mono fun l ⟨wanted, two⟩ => ⟨two, fun φ hφ => ?_⟩
  simpa using (wanted φ hφ).1.ht (v i).form'.map_intCast .refl .refl

theorem poly_families {h : ∀ i, Plan (n i)} (hn : PBd Γ n) (hh : Poly Γ h) (pos : ∀ i, 1 ≤ n i)
    (le : ∀ i, (h i).families ≤ (2 * n i ^ 2) ^ (2 * (n i).log2)) : Poly Γ fun i => (h i).families := by
  have count : PBd Γ fun i => (2 * n i ^ 2).size * (2 * (n i).size) :=
    ((PBd.const 2).mul (hn.pow 2)).lg.mul ((PBd.const 2).mul hn.lg)
  refine .resize_small (by poly [Plan.families]) (Small.nat_le_two_pow count) fun i => (le i).trans ?_
  rw [pow_mul 2]
  have := Nat.lt_size.2 (Nat.log2_self_le (n := n i) (by have := pos i; omega))
  exact (Nat.pow_le_pow_left (Nat.lt_size_self _).le _).trans (Nat.pow_le_pow_right (by positivity) (by omega))

private derive_poly IsomQuery.first IsomQuery.second

/-- The order of `P` is `2n²`, so that the enumeration is complete after as many rounds. -/
private theorem poly_elements {q : Γ.ι → IsomQuery} {l} (hq : Poly Γ q) (hl : Poly Γ l) (v : ∀ i, (q i).Valid)
    (all : ∀ i, AllIn (l i) (q i).group) : Poly Γ fun i => (elementsTask (q i).m).run (l i) :=
  have rounds : Poly Γ fun i => enumerate (2 * (q i).m ^ 2) (l i) := by poly
  rounds.congr fun i => have ⟨_, le⟩ := (v i).card_gen_le (all i); enumerate_eq (all i) le

@[poly] private theorem poly_upTo {l : ∀ i, List (Matrix (Fin (n i)) (Fin (n i)) ℚ)} (hn : PolyU Γ n) (ht : PolyU Γ t)
    (hl : Poly Γ l) : Poly Γ fun i => (elementsUpToTask (n i)).run (l i, t i) := poly_enumerate hn ht hl

@[poly] private theorem poly_classBasisTask {P : ∀ i, List (Matrix (Fin (n i)) (Fin (n i)) ℚ)} (hn : PolyU Γ n)
    (hP : Poly Γ P) : Poly Γ fun i => (classBasisTask (n i)).run (P i, t i) := poly_classBasis hn hP

@[poly] theorem feas_plan {q : Γ.ι → IsomQuery} (hq : Poly Γ q) (v : ∀ i, (q i).Valid) :
    Feas Γ (fun _ => twTask.small c) fun i => plan (q i) := by
  have first i : twTask.Valid (q i).first := (v i).first.1
  have second i : twTask.Valid (q i).second := (v i).first.2
  have left := small_members (IsomQuery.first.poly hq) first
  have right := small_members (IsomQuery.second.poly hq) second
  refine .resize_sure (.bind (Task.feas_ask (by poly) first) ?_) (left.prod right).option fun i h out p hp => ?_
  · have elements := poly_elements (Γ := Γ.ext _ fun i => (ask (S := twSig) (q i).first).Out (twTask.small c))
      hq.weaken .var (fun _ => v _) fun p => (p.2.2 (first _)).1
    refine .bind (by poly) (.bind (.step _ elements.weaken) ?_)
    poly
  · obtain ⟨⟨len, mem⟩, rest⟩ := (v i).members h (out.mono fun _ _ => Task.ans_of_small) p hp
    have short := Nat.mul_le_mul_left 2 ((q i).m.log2_le_self.trans (Nat.le_self_pow two_ne_zero _))
    exact ⟨⟨len.trans_le short, mem⟩, rest⟩

/-! ### Theorem 31.7 -/

@[poly] theorem feas_oshGens {q : Γ.ι → FormQuery} (hq : Poly Γ q) (v : ∀ i, oshTask.Valid (q i)) :
    Feas Γ (fun _ => twTask.small c) fun i => oshGens (q i) :=
  .step_share (poly_dual (FormQuery.poly_G hq) (v · |>.1.form)) fun dual =>
    Task.feas_ask (T := twTask) (TwQuery.poly_of hq.weaken dual) fun _ => valid_osh (v _)

derive_poly TwoQuery.Matches

theorem poly_twoCall {q : Γ.ι → TwoQuery} (hq : Poly Γ q) (v : ∀ i, (q i).Valid) (h : ∀ i, (q i).Matches) :
    Poly Γ fun i => (q i).call := by
  have same {m m' : ℕ} (e : m = m') (A : Matrix (Fin m') (Fin m') ℚ) :
      enc A = enc (A.submatrix (Fin.cast e) (Fin.cast e)) := by subst e; rfl
  have numerators : Poly Γ fun i => ((q i).G'.submatrix (Fin.cast (h i).1) (Fin.cast (h i).1)).map Rat.num :=
    ((TwoQuery.poly_G' hq).of_enc fun i => same (h i).1 _).matrix_map Poly.var.rat_num
  have hG : Poly Γ fun i => (q i).call.G' :=
    numerators.congr fun i => by simp only [TwoQuery.call, dite_eq_left (h i).1]
  exact IsomQuery.poly_of (TwQuery.poly_of (TwoQuery.poly_toFormQuery hq) (poly_dual (by poly) (v · |>.form))) hG
    (poly_dual hG fun i => ((v i).call (h i)).form')

end QL.Pair
