/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Logs.Basic
import QL.P02.Trial.Closest
public import QL.P02.Cut.Poly
import QL.Algo.Lattice.Basis.Poly
import QL.Algo.Lattice.Basis.ListsPoly
import QL.Lattice.Smoothing.Bounds
import QL.Run.Texts.BriskCosts

/-! # Paper 2: sizes and running time in Theorems 6.6 and 8.3 -/

public section

namespace QL.P02

open Euclid Alg Matrix

attribute [local instance] Ties.upward

section
variable {Γ : Ctx} {n i : Γ.ι → ℕ} {κ K : Γ.ι → ℚ} {B : ∀ i, List (QVec (n i))} {o : ∀ i, List (QOut (n i))}

derive_poly meanQ listQ
derive_poly maxCol given unary n
derive_poly startIdx given (Indep B)

@[poly] theorem poly_trialL (hn : PolyU Γ n) : PolyU Γ fun i => trialL (n i) := by poly [trialL]

theorem poly_trialJ (hn : PolyU Γ n) (hκ : Poly Γ κ) (hK : Poly Γ K) (bK : PBd Γ fun i => ⌈K i⌉₊)
    (bκ : PBd Γ fun i => ⌈(κ i)⁻¹⌉₊) (pos : ∀ i, 1 ≤ n i ∧ 0 < κ i ∧ 0 ≤ K i) :
    PolyU Γ fun i => trialJ (n i) (κ i) (K i) :=
  .of_bd (by poly [trialJ]) (.of_le (by poly) fun i => trialJ_le (pos i).1 (pos i).2.1 (pos i).2.2)

/-- The new basis in the last case of step 2. -/
private theorem brisk_newBasis {b s : Γ.ι → ℚ} (hn : PolyU Γ n) (hB : Poly Γ B)
    (picked : Poly Γ fun i => pickBasis (listQ (o i))) (h : ∀ i, Indep (B i))
    (form : ∀ i, ∀ x ∈ o i, trialAns (b i) (B i, s i) x)
    (all : ∀ i, ∀ u ∈ B i, u ∈ listSpan ℚ (listQ (o i))) :
    Brisk Γ (fun _ => ⊤) fun j => newBasis (B j) (listQ (o j)) := by
  have indep i : Indep (pickBasis (listQ (o i))) := (pickBasis_spec _).1
  have len i : (pickBasis (listQ (o i))).length = (B i).length := (pickBasis_listQ (form i) (h i) (all i)).2.1
  have mem i : ∀ u ∈ pickBasis (listQ (o i)), u ∈ listSpan ℤ (B i) := fun u hu =>
    ((pickBasis_listQ (form i) (h i) (all i)).2.2 u hu).1
  refine .step_share (poly_basisFrom hn hB picked h indep len mem) fun basis => ?_
  exact brisk_lllList hn.weaken basis fun _ => ((h _).basisFrom (indep _) (len _) (mem _)).1

open Classical in
/-- The second, third and fourth case of step 2; the span of the list is computed once. -/
private theorem brisk_spans {b s : Γ.ι → ℚ} (hn : PolyU Γ n) (hB : Poly Γ B) (hi : Poly Γ i)
    (hl : Poly Γ fun i => listQ (o i)) (h : ∀ i, Indep (B i)) (form : ∀ i, ∀ x ∈ o i, trialAns (b i) (B i, s i) x) :
    Brisk Γ (fun _ => ⊤) fun j => ((B j).find? (· ∉ listSpan ℚ (listQ (o j)))).elim
      (if i j = 0 then Alg.step [6, 4, 2, 3] (.inr (some (.inl (listQ (o j))))) else
        (newBasis (B j) (listQ (o j))).bind fun B => .pure (.inl (B, i j - 1) : _ ⊕ Answer (n j)))
      fun u => Alg.step [6, 4, 2, 2] (.inr (some (.inr (u - projL (listQ (o j)) *ᵥ u)))) := by
  have picked := poly_pickBasis_list hl
  refine .share (poly_spanQ hn hl) ?_
  keep span
  have found : Poly Γ fun i => (B i).find? (· ∉ listSpan ℚ (listQ (o i))) :=
    hB.list_find? (Poly.sub_mem (.const 1) .var span.weaken).not.decide
  have projection : Poly Γ fun i => projL (listQ (o i)) := span.projOf
  have new := brisk_newBasis (Γ := Γ.sub fun i => (B i).find? (· ∉ listSpan ℚ (listQ (o i))) = none) hn.weakenSub
    hB.weakenSub picked.weakenSub (fun p => h p.1) (fun p => form p.1) fun p => by simpa using p.2
  clear h form
  exact .option_elim found (.ite (by poly) (.step _ (by poly)) (new.weakenSub.bind (.pure (by poly))))
    (.step _ (by poly))

/-- The computation after the runs of the trial. -/
theorem brisk_passNext {b s : Γ.ι → ℚ} (hn : PolyU Γ n) (hκ : Poly Γ κ) (hB : Poly Γ B) (hi : Poly Γ i) (ho : Poly Γ o)
    (h : ∀ i, Indep (B i)) (form : ∀ i, ∀ x ∈ o i, trialAns (b i) (B i, s i) x) :
    Brisk Γ (fun _ => ⊤) fun j => passNext (κ j) (B j) (i j) (o j) := by
  classical
  refine .step_share (meanQ.poly ho hn) fun mean => .step_share (listQ.poly ho.weaken) fun list => ?_
  have spans := brisk_spans hn.weaken.weaken hB.weaken.weaken hi.weaken.weaken list (fun p => h p.1.1)
    fun p => form p.1.1
  clear ho h form
  refine .ite (by poly) (.step _ (by poly)) (spans.weakenSub.congr fun p => ?_)
  cases (B p.1.1.1).find? (· ∉ listSpan ℚ (listQ (o p.1.1.1))) <;> rfl

end

section
variable {Γ : Ctx} {k : Γ.ι → ℕ} {B : ∀ i, List (QVec (k i))} {t v : ∀ i, QVec (k i)}

derive_poly embed

/-- The tests read the HNF basis of the lattice. -/
private theorem poly_candidates {d : Γ.ι → ℚ} {S : ∀ i, List (QVec (k i + 1))}
    (lattice : Poly Γ fun i => listSpan ℤ (B i)) (ht : Poly Γ t) (hd : Poly Γ d) (hS : Poly Γ S) :
    Poly Γ fun i => candidates (B i) (t i) (d i) (S i) := by
  classical
  have hn : PolyU Γ k := ht.enum_of_fun.un
  have member : Poly (Γ.all fun i => QVec (k i + 1)) fun p => t p.1 - Fin.init p.2.1 ∈ listSpan ℤ (B p.1) :=
    .zmem (by poly) lattice.weaken fun _ => fg_listSpan _
  unfold candidates
  exact .list_filterMap (by poly) (.ite' (.and (by poly) member.ofAll.weakenSub) (by poly) .none)

private theorem poly_radius (hv : Poly Γ v) (ht : Poly Γ t) :
    Poly Γ fun i => (2 : ℚ) ^ Int.clog 4 (normSq (v i - t i)) :=
  have dist : Poly Γ fun i => normSq (v i - t i) := poly_normSq (.pi_sub hv ht (by poly))
  (Poly.const 2).rat_zpow ((Poly.const 4).rat_clog dist) (.rat_clog dist)

variable (hB : Poly Γ B) (ht : Poly Γ t) (h : ∀ i, Indep (B i))
include hB ht h

theorem poly_nearest_lll : Poly Γ fun i => nearest (lll (B i)) (t i) := poly_nearest (by poly) ht fun i => (h i).lll.1

private theorem poly_embedScale : Poly (Γ.ext (fun _ => ℕ) fun i j => j ∈ List.range (k i + 4))
    fun p => embedScale (B p.1) (t p.1) p.2.1 := by
  have radius : Poly Γ fun i => embedRadius (B i) (t i) := poly_radius (poly_nearest_lll hB ht h) ht
  have index : PolyU (Γ.ext (fun _ => ℕ) fun i j => j ∈ List.range (k i + 4)) fun p => p.2.1 := by poly
  poly [embedScale]

omit hB ht in
private theorem indep_embed (i j) : Indep (embed (B i) (t i) (embedScale (B i) (t i) j)) :=
  (h i).embed _ (embedScale_pos ..).ne'

variable (two_le : ∀ i, 2 ≤ k i + 1)
include two_le

private theorem small_closestSub_asked :
    Small Γ (fun i => List (QVec (k i + 1)) × ℚ) fun i q => (closestSub (B i) (t i)).Asked ⊤ q := by
  have hn : PolyU Γ k := ht.enum_of_fun.un
  have hd := poly_embedScale hB ht h
  refine ((Small.mem (l := fun i => List.range (k i + 4)) (by poly)).bind
    (small_cut_pairs hn.un_succ.weaken (embed.poly hB.weaken ht.weaken hd) (fun _ => indep_embed h ..)
      (fun p => two_le p.1) hd fun _ => embedScale_pos ..)).mono fun i => ?_
  exact closestSub_cases (Φ := (·.Asks ⊤ _)) (h i) (fun _ => .step) (fun _ => .bind (.mapA fun j hj =>
    .step_bind (.bind (fun q o => ⟨j, hj, o⟩) fun _ _ => .step)) fun _ _ => .step)
    (fun o => o.computed.asks_bind) fun _ _ _ => .step_bind

/-- One run. -/
private theorem brisk_embedRun {ans : ∀ i, AllowedAnswers (subSig (k i + 1))} (hans : SmallAns Γ ans) {j : Γ.ι → ℕ}
    (lattice : Poly Γ fun i => listSpan ℤ (B i)) (hr : Poly Γ fun i => embedRadius (B i) (t i)) (hj : PolyU Γ j) :
    Brisk Γ ans fun i => embedRun (B i) (t i) (embedRadius (B i) (t i)) (j i) := by
  refine .step_share (by poly) fun hd => ?_
  have run := swift_cut ht.enum_of_fun.un.un_succ.weaken (embed.poly hB.weaken ht.weaken hd)
    (fun _ => indep_embed h ..) (fun p => two_le p.1) hd (fun _ => embedScale_pos ..) (hans.le Ctx.Le.refl.ext)
  exact run.bind (.step _ (poly_candidates lattice.weaken⁺ ht.weaken⁺ hd.weaken (by poly [CutOut.list])))

/-- The algorithm from the vector `v₀` on. -/
private theorem brisk_embedRuns {ans : ∀ i, AllowedAnswers (subSig (k i + 1))} (hans : SmallAns Γ ans)
    (lattice : Poly Γ fun i => listSpan ℤ (B i)) (start : Poly Γ fun i => nearest (lll (B i)) (t i))
    (hr : Poly Γ fun i => embedRadius (B i) (t i)) : Brisk Γ ans fun i => embedRuns (B i) (t i) := by
  have hn : PolyU Γ k := ht.enum_of_fun.un
  refine .bind (.mapA (Poly.list_range (hn.un_add (.un_const 4))) ?_) (.step _ (by poly))
  exact brisk_embedRun hB.weaken ht.weaken (fun _ => h _) (fun _ => two_le _) (hans.le Ctx.Le.refl.ext) lattice.weaken
    hr.weaken (.of_bd .var ((hn.bd.add (.const 4)).weaken.of_le fun p => (List.mem_range.1 p.2.2).le))

omit two_le in
private theorem small_closestSub {ans : ∀ i, AllowedAnswers (subSig (k i + 1))} :
    Small Γ (fun i => QVec (k i)) fun i => (closestSub (B i) (t i)).Out (ans i) := by
  have dist : Poly Γ fun i => normSq (nearest (lll (B i)) (t i) - t i) :=
    poly_normSq (.pi_sub (poly_nearest_lll hB ht h) ht (by poly))
  have hk := ht.enum_of_fun
  refine ((small_short hk.un (ht.cons hB) dist).image (f := fun i w => w + t i) (by poly)).mono fun i v out => ?_
  obtain ⟨mem, close⟩ := sure_closestSub (h i) v (out.mono fun _ _ _ => trivial)
  exact ⟨v - t i, ⟨sub_mem (Submodule.span_mono (fun _ => .tail _) mem) (Submodule.subset_span (.head _)), close⟩,
    (sub_add_cancel ..).symm⟩

/-- The HNF basis of `L₀`, which all tests `x ∈ L₀` read, is computed once. -/
private theorem brisk_closestSub {ans : ∀ i, AllowedAnswers (subSig (k i + 1))} (hans : SmallAns Γ ans) :
    Brisk Γ ans fun i => closestSub (B i) (t i) := by
  have hn : PolyU Γ k := ht.enum_of_fun.un
  refine .resize ?_ (small_closestSub hB ht h)
  refine .share (poly_spanZ hn hB) ?_
  keep lattice
  have inside : Poly Γ fun i => t i ∈ listSpan ℤ (B i) := .zmem ht lattice fun _ => fg_listSpan _
  refine .bind (.step _ (by classical exact inside.decide)) (.ite (by poly) (.step _ ht.weaken.weakenSub) ?_)
  refine (brisk_lllList hn hB h).weaken.weakenSub.compute.bind_share (fun _ => .compute sure_lllList) fun reduced => ?_
  have plane := brisk_nearestText hn.weaken.weakenSub.weaken reduced ht.weaken.weakenSub.weaken fun _ => (h _).lll.1
  refine plane.compute.bind_share (fun _ => .compute fun _ => out_nearestText.1) fun start => ?_
  refine .step_share (poly_radius start (by poly)) fun radius => ?_
  exact brisk_embedRuns (by poly) (by poly) (fun _ => h _) (fun _ => two_le _)
    (hans.le Ctx.Le.refl.ext.sub.ext.ext.ext) (by poly) start.weaken radius

end

/-- Proof of Theorem 6.6: the widths are `2^i s₀` with `i < n`, and the vectors of a reduced basis have norm at most
`√n` times the bound for the Gram-Schmidt norms. -/
private theorem normSq_le {n : ℕ} {b s₀ : ℚ} {M x} (hb : 0 < b) (hs : 0 ≤ s₀) (h : PassInv (n := n) b s₀ M x) :
    ∀ u ∈ x.1, normSq u ≤ n * (2 * b * (2 ^ n * s₀)) ^ 2 := by
  have gs_le : maxGramSchmidtNorm (fam x.1) ≤ 2 * b * (2 ^ n * s₀) :=
    calc _ ≤ 2 * b * ((2 ^ x.2 * s₀ : ℚ) : ℝ) := (div_le_iff₀' (by positivity)).1 h.pair.le
      _ ≤ _ := by
          push_cast
          gcongr
          exacts [one_le_two, h.lt.le]
  exact h.pair.indep.normSq_le h.red.size (mod_cast pow_le_pow_left₀ (maxGramSchmidtNorm_nonneg _) gs_le 2)

variable {Γ : Ctx} {n J : Γ.ι → ℕ} {ε : Γ.ι → ℝ} {b P κ K η d : Γ.ι → ℚ}

/-- The parameters of IterateTrials are given. -/
structure PassGiven (Γ : Ctx) (n : Γ.ι → ℕ) (ε : Γ.ι → ℝ) (b P κ K η : Γ.ι → ℚ) : Prop where
  hn : PolyU Γ n
  hb : Poly Γ b
  hP : Poly Γ P
  hη : Poly Γ η
  le_η : ∀ i, integerSmoothing (ε i) ≤ η i
  params : ∀ i, TrialParams (n i) (ε i) (b i) (P i) (κ i) (K i)

namespace PassGiven

variable (g : PassGiven Γ n ε b P κ K η) {B : ∀ i, List (QVec (n i))} {ans : ∀ i, AllowedAnswers (trialSig (n i))}
include g

local_rules [le] PassGiven

theorem polyU_trialJ (hκ : Poly Γ κ) (hK : Poly Γ K) (bK : PBd Γ fun i => ⌈K i⌉₊) (bκ : PBd Γ fun i => ⌈(κ i)⁻¹⌉₊) :
    PolyU Γ fun i => trialJ (n i) (κ i) (K i) :=
  poly_trialJ g.hn hκ hK bK bκ fun i => ⟨one_le_two.trans (g.params i).two_le, mod_cast (g.params i).kappa_pos,
    zero_le_one.trans (mod_cast (g.params i).one_le_K)⟩

/-- The pair of a round. -/
private theorem poly_pair (hd : Poly Γ d) :
    Poly (Γ.ext _ fun i => PassInv (b i) (P i * η i * d i) (latL (B i))) fun p =>
      (p.2.1.1, 2 ^ p.2.1.2 * (P p.1 * η p.1 * d p.1)) := by poly

section
variable (hB : Poly Γ B) (hd : Poly Γ d) (h : ∀ i, Bounded (B i) (d i))
include hB hd h

private theorem small_passInv :
    Small Γ (fun i => List (QVec (n i)) × ℕ) fun i => PassInv (b i) (P i * η i * d i) (latL (B i)) := by
  have pos i : 0 ≤ P i * η i * d i := by
    have η₀ : (0 : ℚ) < η i := by exact_mod_cast (etaZ_pos (g.params i).eps_pos).trans_le (g.le_η i)
    positivity [(g.params i).P_pos, (h i).pos]
  have bound : Poly Γ fun i => (n i : ℚ) * (2 * b i * (2 ^ n i * (P i * η i * d i))) ^ 2 := by
    obtain ⟨hn, hb, hP, hη, -, -⟩ := g
    poly
  refine (((small_short g.hn hB bound).list g.hn.bd).prod (.nat_le g.hn.toPoly)).mono fun i x inv =>
    ⟨⟨inv.pair.indep.length_le, fun u hu => ⟨?_, normSq_le (g.params i).b_pos (pos i) inv u hu⟩⟩, inv.lt.le⟩
  exact mem_spanZ.2 (inv.lat ▸ mem_spanZ.1 (Submodule.subset_span hu))

/-- IterateTrials: the sizes of the pairs, for arbitrary procedures. -/
theorem small_pass_asked : Small Γ (fun i => List (QVec (n i)) × ℚ) fun i q =>
    (pass (J i) (b i) (P i) (κ i) (η i) (B i) (d i)).Asked (trialAns (b i)) q := by
  refine ((g.small_passInv hB hd h).image (f := fun i x => (x.1, 2 ^ x.2 * (P i * η i * d i))) (g.poly_pair hd)).mono ?_
  refine fun i => show Asks _ (pass ..) _ from .step_bind (.step_bind ?_)
  rintro q ⟨x, reach, asked⟩
  have inv : PassInv (b i) (P i * η i * d i) (latL (B i)) x :=
    reach.inv (passInv_start (g.params i) (g.le_η i) (h i)) fun _ _ inv o =>
      (inv.round (g.params i).b_pos (fun _ => id) o).1
  exact ⟨x, inv, asks_passRound q asked⟩

variable (hκ : Poly Γ κ) (hJ : PolyU Γ J)
  (form : ∀ i q o, TrialPair (b i) q.1 q.2 → latL q.1 = latL (B i) → ans i q o → trialAns (b i) q o)
  (hans : SmallAns Γ ans)
include hκ hJ form hans

omit hB hd h in
/-- Step 2 in the state `x`; the pair for the runs is formed once. -/
private theorem brisk_round {s : Γ.ι → ℚ} {x : ∀ i, List (QVec (n i)) × ℕ} (hs : Poly Γ s) (hx : Poly Γ x)
    (lt : ∀ i, (x i).2 < n i) (pair : ∀ i, TrialPair (b i) (x i).1 (2 ^ (x i).2 * s i))
    (lat : ∀ i, latL (x i).1 = latL (B i)) : Brisk Γ ans fun i =>
      (runTrials (J i) (x i).1 (2 ^ (x i).2 * s i)).bind fun o => compute (passNext (κ i) (x i).1 (x i).2 o) := by
  have query := hx.fst.mk (((Poly.const 2).rat_pow (.of_le hx.snd g.hn fun i => (lt i).le)).rat_mul hs)
  refine .share query ?_
  keep query
  have run : Brisk Γ ans fun i => ask (S := trialSig (n i)) ((x i).1, 2 ^ (x i).2 * s i) :=
    .ask (S := fun i => trialSig (n i)) query (Small.mono hans fun _ _ answer => ⟨_, answer⟩)
  refine .bind (.collect_unary hJ run.weaken) (.compute ?_)
  exact brisk_passNext g.hn.weaken hκ.weaken hx.weaken.fst hx.weaken.snd .var (fun p => (pair _).indep)
    fun p y hy => form _ _ y (pair _) (lat _) (out_runTrials p.2.2 y hy)

/-- The rounds, from the numbers of step 1. -/
private theorem brisk_rounds (width : Poly Γ fun i => P i * η i * d i)
    (first : Poly Γ fun i => startIdx (B i) (b i * (P i * η i * d i))) : Brisk Γ ans fun i =>
      .loop (passRound (J i) (κ i) (P i * η i * d i)) (B i, startIdx (B i) (b i * (P i * η i * d i))) := by
  have start i : PassInv (b i) (P i * η i * d i) (latL (B i)) _ := passInv_start (g.params i) (g.le_η i) (h i)
  refine .loop_measure (fun i => PassInv (b i) (P i * η i * d i) (latL (B i))) (fun _ x => x.2) (hB.mk first)
    (.step_share .var fun state => ?_) (g.small_passInv hB hd h) (by poly) start
    fun i x x' inv => inv.round (g.params i).b_pos fun y => form i _ y inv.pair inv.lat
  exact (g.le Ctx.Le.refl.ext.ext).brisk_round hκ.weaken.weaken hJ.weaken.weaken (fun p => form p.1.1)
    (hans.le Ctx.Le.refl.ext.ext) width.weaken.weaken state (fun p => p.1.2.2.lt) (fun p => p.1.2.2.pair)
    fun p => p.1.2.2.lat

/-- IterateTrials: the running time. -/
theorem brisk_pass : Brisk Γ ans fun i => pass (J i) (b i) (P i) (κ i) (η i) (B i) (d i) := by
  refine .step_share ((g.hP.rat_mul g.hη).rat_mul hd) fun width => ?_
  refine .step_share (startIdx.poly hB.weaken (g.hb.weaken.rat_mul width) fun p => (h p.1).indep) fun first => ?_
  exact (g.le Ctx.Le.refl.ext.ext).brisk_rounds hB.weaken.weaken hd.weaken.weaken (fun p => h p.1.1) hκ.weaken.weaken
    hJ.weaken.weaken (fun p => form p.1.1) (hans.le Ctx.Le.refl.ext.ext) width.weaken first

end

variable {ok : ∀ i, List (QVec (n i)) → ℚ → Prop} {cls : ∀ i, Submodule ℤ (Vec (Fin (n i))) → Prop} {α : Γ.ι → Type}
  {t : ∀ i, Alg (subSig (n i)) (α i)} (asks : ∀ i, (t i).Asks ⊤ fun q => ok i q.1 q.2 ∧ 0 < q.2)
  (hok : ∀ i B d, ok i B d → Bounded B d ∧ cls i (latL B))
  (small : Small Γ (fun i => List (QVec (n i)) × ℚ) fun i q => (t i).Asked ⊤ q)
include asks hok small

/-- The calls to Sub are answered by IterateTrials: sizes. -/
theorem small_viaTrials_asked : Small Γ (fun i => List (QVec (n i)) × ℚ) fun i q =>
      (viaTrials (J i) (b i) (P i) (κ i) (η i) (t i)).Asked (trialAns (b i)) q := by
  refine (small.bind (PassGiven.small_pass_asked (Γ := Γ.ext _ fun i q => (t i).Asked ⊤ q) (J := fun p => J p.1)
    (g.le Ctx.Le.refl.ext) Poly.var.fst Poly.var.snd fun p => (hok _ _ _ (asks _ _ p.2.2).1).1)).mono fun _ => ?_
  refine show Asks _ (viaTrials ..) _ from .step_bind fun _ asked => ?_
  obtain ⟨q, outer, inner⟩ := asked_subst asked
  exact ⟨q, outer.mono fun _ _ _ => trivial, inner⟩

/-- The calls to Sub are answered by IterateTrials: time. The numbers `b`, `P`, `η̂`, `κ` are computed once. -/
theorem brisk_viaTrials [∀ i, Enc (α i)] (hκ : Poly Γ κ) (hJ : PolyU Γ J)
    (ht : ∀ ans' : ∀ i, AllowedAnswers (subSig (n i)), SmallAns Γ ans' → Brisk Γ ans' t)
    (form : ∀ i q o, TrialPair (b i) q.1 q.2 → cls i (latL q.1) → ans i q o → trialAns (b i) q o)
    (hans : SmallAns Γ ans) : Brisk Γ ans fun i => viaTrials (J i) (b i) (P i) (κ i) (η i) (t i) := by
  have allowed {i q} (asked : (t i).Asked ⊤ q) := hok _ _ _ (asks _ _ asked).1
  have run {Δ : Ctx} {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) (numbers : Poly Δ fun j => (b (φ j), P (φ j), η (φ j), κ (φ j)))
      (hJ : PolyU Δ fun j => J (φ j)) :
      Brisk (Δ.ext (fun j => List (QVec (n (φ j))) × ℚ) fun j q => (t (φ j)).Asked ⊤ q) (fun p => ans (φ p.1))
        fun p => pass (J (φ p.1)) (b (φ p.1)) (P (φ p.1)) (κ (φ p.1)) (η (φ p.1)) p.2.1.1 p.2.1.2 :=
    brisk_pass ⟨g.hn.le hφ.ext, numbers.weaken.fst, numbers.weaken.snd.fst, numbers.weaken.snd.snd.fst,
      fun _ => g.le_η _, fun _ => g.params _⟩ Poly.var.fst Poly.var.snd (fun p => (allowed p.2.2).1)
      numbers.weaken.snd.snd.snd hJ.weaken (fun p q o pair lat => form _ q o pair (lat ▸ (allowed p.2.2).2))
      (hans.le hφ.ext)
  have numbers := g.hb.mk (g.hP.mk (g.hη.mk hκ))
  have outer := ht _ (smallAns_of_pairs small
    (out := fun i q => (pass (J i) (b i) (P i) (κ i) (η i) q.1 q.2).Out (ans i)) (run .refl numbers hJ).feas.small)
  exact .share numbers fun numbers => .step_share hJ.weaken fun kept => .subst outer.weaken.weaken
    ((run Ctx.Le.refl.ext.ext numbers.weaken kept).le
      (Ctx.Le.refl.ext.cut .var fun p => p.2.2.mono fun _ _ _ => trivial))
    (fun i q asked a out => ⟨asked.mono fun _ _ _ => trivial, out⟩) fun _ _ => trivial

end PassGiven

variable (hb : Poly Γ b) (hP : Poly Γ P) (hη : Poly Γ η) (le : ∀ i, integerSmoothing (ε i) ≤ η i)
include hb hP hη le

section
variable {B : ∀ i, List (QVec (n i))} {ans : ∀ i, AllowedAnswers (trialSig (n i))}
  (hp : ∀ i, TrialParams (n i) (ε i) (b i) (P i) (κ i) (K i)) {ok : ∀ i, List (QVec (n i)) → ℚ → Prop}
  {cls : ∀ i, Submodule ℤ (Vec (Fin (n i))) → Prop} {D fix} (V : Variants Γ D fix ok cls) (hB : Poly Γ B)
  (h : ∀ i, Indep (B i)) (c : ∀ i, cls i (latL (B i)))
include hp V hB h c

/-- P02 Theorem 6.6, for a variant of DilateReduce: the sizes of the pairs `(B, s)`. -/
theorem Variants.small_fromTrials_asked : Small Γ (fun i => List (QVec (n i)) × ℚ) fun i q =>
    (fromTrialsWith (scalesWith (cutWith (D i) (fix i))) (b i) (P i) (κ i) (K i) (η i) (B i)).Asked
      (trialAns (b i)) q := by
  have scales i := (V.variant i).scales_spec (hp i).eps_pos (hp i).lt_one (h i) (c i)
  exact PassGiven.small_viaTrials_asked ⟨V.dim, hb, hP, hη, le, hp⟩ (fun i => (scales i).asks)
    (fun i => (V.variant i).bounded) (V.small_scales_asked hB h c)

/-- P02 Theorem 6.6, for a variant of DilateReduce: the running time. -/
theorem Variants.brisk_fromTrials (hκ : Poly Γ κ) (hK : Poly Γ K) (bK : PBd Γ fun i => ⌈K i⌉₊)
    (bκ : PBd Γ fun i => ⌈(κ i)⁻¹⌉₊)
    (form : ∀ i q o, TrialPair (b i) q.1 q.2 → cls i (latL q.1) → ans i q o → trialAns (b i) q o)
    (hans : SmallAns Γ ans) :
    Brisk Γ ans fun i => fromTrialsWith (scalesWith (cutWith (D i) (fix i))) (b i) (P i) (κ i) (K i) (η i) (B i) := by
  have g : PassGiven Γ n ε b P κ K η := ⟨V.dim, hb, hP, hη, le, hp⟩
  have scales i := (V.variant i).scales_spec (hp i).eps_pos (hp i).lt_one (h i) (c i)
  exact g.brisk_viaTrials (fun i => (scales i).asks) (fun i => (V.variant i).bounded) (V.small_scales_asked hB h c) hκ
    (g.polyU_trialJ hκ hK bK bκ) (fun _ => V.brisk_scales hB h c) form hans

end

variable {B : ∀ i, List (QVec (n i))} {t : ∀ i, QVec (n i)} {ans : ∀ i, AllowedAnswers (trialSig (n i + 1))}
  (hB : Poly Γ B) (ht : Poly Γ t) (hp : ∀ i, TrialParams (n i + 1) (ε i) (b i) (P i) (κ i) (K i)) (h : ∀ i, Indep (B i))
include hB ht hp h

/-- P02 Theorem 8.3: the sizes of the pairs `(B, s)`. -/
theorem small_closest_asked : Small Γ (fun i => List (QVec (n i + 1)) × ℚ) fun i q =>
    (closest (b i) (P i) (κ i) (K i) (η i) (B i) (t i)).Asked (trialAns (b i)) q :=
  PassGiven.small_viaTrials_asked ⟨ht.enum_of_fun.un.un_succ, hb, hP, hη, le, hp⟩
    (fun i => (calls_closestSub (hp i) (h i)).asks) (fun i => (variant_dil (hp i).two_le).bounded)
    (small_closestSub_asked hB ht h fun i => (hp i).two_le)

/-- P02 Theorem 8.3: the running time. -/
theorem brisk_closest (hκ : Poly Γ κ) (hK : Poly Γ K) (bK : PBd Γ fun i => ⌈K i⌉₊) (bκ : PBd Γ fun i => ⌈(κ i)⁻¹⌉₊)
    (bb : PBd Γ fun i => ⌈b i * P i * η i⌉₊) (form : ∀ i q o, TrialPair (b i) q.1 q.2 → ans i q o → trialAns (b i) q o)
    (hans : SmallAns Γ ans) : Brisk Γ ans fun i => closest (b i) (P i) (κ i) (K i) (η i) (B i) (t i) := by
  have hn : PolyU Γ fun i => n i + 1 := ht.enum_of_fun.un.un_succ
  have g : PassGiven Γ (n · + 1) ε b P κ K η := ⟨hn, hb, hP, hη, le, hp⟩
  have hJ : PolyU Γ fun i => closestJ (n i + 1) (b i) (P i) (κ i) (K i) (η i) := by
    have hJ₀ : Poly Γ fun i => trialJ (n i + 1) (κ i) (K i) := (g.polyU_trialJ hκ hK bK bκ).toPoly
    have le i := closestJ_le (b := b i) (P := P i) (η := η i) (K := K i) (n i).succ_pos
      (mod_cast (hp i).kappa_pos : 0 < κ i)
      (zero_le_one.trans (mod_cast (hp i).one_le_K))
    clear g hp h
    exact .of_bd (by poly [closestJ]) (.of_le (by poly) le)
  exact g.brisk_viaTrials (fun i => (calls_closestSub (hp i) (h i)).asks) (fun i => (variant_dil (hp i).two_le).bounded)
    (small_closestSub_asked hB ht h fun i => (hp i).two_le) hκ hJ
    (fun _ => brisk_closestSub hB ht h fun i => (hp i).two_le) (fun i q o pair _ => form i q o pair) hans

end QL.P02
