/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Logs.Basic
import QL.P02.Tower.Succ
import QL.P02.Tower.Periods
import QL.P02.Tower.Transcript
public import QL.P02.Tower.Inv
public import QL.Prob.Tail.Successes
public import PaperDetails.Common.Alg.Logged
import QL.Prob.Tail.Chernoff

/-! # Paper 2, Lemma 11.9: independence of the attempts; the lemma -/

public section

namespace QL.P02.Tw

open Common Alg Real
open PMF (uniformOnSet mem_of_mem_support_uniformOnSet)

variable {n m q : ℕ} {T : Tw n m q} {P : List T.Led} {j β : ℕ} {log : T.Log} {a : Input n T.modulus}

variable (T) in
/-- The indices, apart from its own, of the elements that an attempt with the batch `β` reads. -/
private def seen (P : List T.Led) (j β : ℕ) : Set (Fin T.mb) := {i | T.level i < j ∨ i ∈ T.leads P β}

variable (T) in
/-- The bound for the probability that too few attempts of level `j + 1` succeed, given that `U ≥ g/2`. -/
private noncomputable def fewBd (j : ℕ) : ℝ := if j + 1 ≤ T.js then 1 / (40 * (T.js + 1)) else 1 / 40

private theorem fewBd_nonneg : 0 ≤ fewBd T j := by
  unfold fewBd
  split_ifs <;> positivity

private theorem Ready.level_le (hP : T.Ready j P) {i} (h : i ∈ seen T P j β) : T.level i ≤ j :=
  h.elim le_of_lt fun h => (hP.level_of_mem_leads i h).le

/-- Different batches have different leading indices. -/
private theorem Shape.eq_of_mem_leads (hP : T.Shape j P) {β' i} (h : i ∈ T.leads P β) (h' : i ∈ T.leads P β') :
    β = β' := by
  obtain ⟨x, hx, lower, upper, e⟩ := h
  obtain ⟨x', hx', lower', upper', e'⟩ := h'
  obtain rfl := hP.eq_of_lead_eq hx hx' (e.trans e'.symm)
  rw [mul_assoc] at lower lower' upper upper'
  exact le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (lower.trans_lt upper')))
    (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (lower'.trans_lt upper)))

private theorem Batch.vanish_seen {E s} (h : T.Batch E P β T.a s) (hP : T.Ready j P) (hβ : β < T.μ) :
    ∀ c ∈ T.readsAtt s, ∀ i ∉ seen T P j β, c.2 i = 0 := by
  have tuple (k) (hk : k < T.a) (t) (i) (hi : i ∉ seen T P j β) : T.tuple P β k t i = 0 := by
    obtain ⟨h, e⟩ := hP.tuple_eq hβ hk t
    obtain ⟨lower, upper⟩ := position_mem (β := β) hk t
    rw [e]
    exact (hP.member _ (List.getElem_mem h)).vanish i (fun e => hi (.inr ⟨_, h, lower, upper, e.symm⟩))
      (not_lt.1 fun lt => hi (.inl lt))
  exact (h.mem (Z := T.vanish (seen T P j β)ᶜ) fun k hk t =>
    ⟨tuple k hk t, fun i hi => by simp [shrink, tuple k hk t i hi]⟩).2

/-! ## Independent attempts -/

private theorem map_min_successes (ν : PMF Bool) (N r : ℕ) : (ν.successes (N + 1)).map (min r) =
    ((ν.successes N).map (min r)).bind fun c => ν.map fun b => min r (c + b.toNat) := by
  rw [PMF.successes_succ, PMF.map_bind, PMF.bind_map]
  simp only [PMF.map_comp, Function.comp_def]
  exact congrArg _ (funext fun c => congrArg (PMF.map · ν) (funext fun b => by omega))

/-- The Chernoff bound: fewer than `r` successes, when their expectation is at least `2 r`. -/
private theorem pr_wins_lt {ν : PMF Bool} {N r : ℕ} (h : 2 * r ≤ N * ν.prob {true}) :
    (ν.successes N).prob {c | c < r} ≤ exp (-(2 * r / 8)) := by
  have mean : (ν.expectation fun b => (b.toNat : ℝ)) = ν.prob {true} := by simp [PMF.ex_bool]
  refine le_trans ?_ (PMF.pr_pi_sum_le_half (fun _ : Fin N => ν) (f := fun _ b => (b.toNat : ℝ))
    (by rintro _ (_ | _) <;> simp) (by positivity) (by simpa [mean] using h))
  rw [PMF.successes_eq, PMF.pr_map]
  refine PMF.pr_mono _ fun b (lt : ∑ i, (b i).toNat < r) => ?_
  simpa using (Nat.cast_le (α := ℝ)).2 lt.le

private theorem pr_wins_lt_one {ν : PMF Bool} {N : ℕ} : (ν.successes N).prob {c | c < 1} ≤ exp (-(N * ν.prob {true})) :=
  (ν.pr_successes_lt_one N).trans_le (by simpa using Real.one_sub_pow_le_exp (ν.pr_le_one {true}) N)

/-- Too few of the attempts succeed, each with probability at least `g/2`. -/
private theorem pr_wins_le (hT : T.Valid) (hj : j ≤ T.js) {ν : PMF Bool} (hU : (T.g / 2 : ℝ) ≤ ν.prob {true}) :
    (ν.successes (T.indices (j + 1)).length).prob {c | c < T.target (j + 1)} ≤ fewBd T j := by
  have g0 : (0 : ℝ) < T.g := mod_cast hT.g_pos
  rw [hT.length_indices, ite_eq_right j.succ_ne_zero, target, fewBd]
  split_ifs with inner last
  · have mean : 2 * T.p ≤ T.p' * ν.prob {true} := by logs [p']
    calc _ ≤ exp (-(2 * T.p / 8)) := pr_wins_lt mean
      _ = exp (-(T.p / 4)) := by ring_nf
      _ ≤ _ := hT.exp_p_le
  · have mean : 4 ≤ T.p'' * ν.prob {true} := by logs [p'']
    have small : exp (-4) < 1 / 40 := by logs
    calc _ ≤ exp (-(T.p'' * ν.prob {true})) := pr_wins_lt_one
      _ ≤ exp (-4) := by gcongr
      _ ≤ 1 / 40 := small.le
  · omega

/-! ## The numbers `U_β` -/

private theorem map_fibre_single [NeZero q] {l : Fin T.mb} (hl : T.level l = j + 1) (a : Input n T.modulus) :
    ((uniformOnSet (T.fiber j {l})).map fun e => (a + e) l) = uniformLaw _ := by
  have surj : AddSubgroup.map (Pi.evalAddMonoidHom _ l) (T.fiber j {l}) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ⟨Pi.single l x, fun l' => ⟨fun h => Pi.single_eq_of_ne h _, fun h => ?_⟩, by simp⟩
    rw [Pi.single_eq_of_ne (by grind), smul_zero]
  rw [← PMF.map_add_left_uniform (a l), ← PMF.uniformOnSet_of_forall AddSubgroup.mem_top,
    ← PMF.map_hom_uniformOnSet ((AddSubgroup.coe_map ..).symm.trans (congrArg _ surj)), PMF.map_comp]
  rfl

private theorem read_add_of_tor_eq_zero [NeZero q] {e : Input n T.modulus} {c} (h : e.tor c = 0) :
    a.read q c = (a + e).read q c := by
  simp only [Input.read_eq, a.add_tor, h, add_zero]

variable [NeZero q] [NeZero m] {𝒪 : SisOrc n m q}

variable (T 𝒪) in
/-- The probability that the attempt for `l` succeeds, given the batch `β` and the elements other than `𝐚_l`. -/
private noncomputable def succ (P : List T.Led) (j : ℕ) (l : Fin T.mb) (β : ℕ) (a : Input n T.modulus) : ℝ :=
  ((uniformOnSet (T.fiber j {l})).bind fun e => T.batchLaw 𝒪 ((a + e).read q ∘ T.lift (j + 1) l) P β T.a).prob
    {s | T.Wins (j + 1) s}

/-- An attempt reads the elements at the indices in `seen`, and `q^(E_(j+1)) 𝐚_l` for the uniform element `𝐚_l`. -/
private theorem bind_fibre_single (hP : T.Ready j P) (hβ : β < T.μ) {l : Fin T.mb} (hl : T.level l = j + 1)
    {b : Input n T.modulus} (agree : ∀ i ∈ seen T P j β, a i = b i) (N) [NeZero N] (hN : T.modulus l = N) :
    ((uniformOnSet (T.fiber j {l})).bind fun e => T.batchLaw 𝒪 ((b + e).read q ∘ T.lift (j + 1) l) P β T.a) =
      (uniformLaw (Fin n → ZMod N)).bind fun x => T.batchLaw 𝒪
        (fun c i => ofTor q ((c.1 • (q : ℤ) ^ T.E (j + 1) • (fun i => toTor N (x i)) + a.tor c.2) i)) P β T.a := by
  subst hN
  rw [← map_fibre_single hl b, PMF.bind_map]
  refine PMF.bind_congr_support fun e he => (local_batchLaw.eq fun s hs c hc => ?_).symm
  have same : (b + e).tor c.2 = a.tor c.2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases mem : i ∈ seen T P j β
    · have ne : i ≠ l := by grind [hP.level_le mem]
      unfold Input.el
      rw [Pi.add_apply, ((mem_of_mem_support_uniformOnSet he) i).1 ne, add_zero, agree i mem]
    · simp [(batch_of_mem hs).vanish_seen hP hβ c hc i mem]
  simp only [Function.comp, Input.read_eq, lift, Input.tor_add, Input.tor_smul, same, start, Input.tor_single]
  rfl

/-- The number `U_β` depends neither on the index nor on the elements that the attempt does not read. -/
private theorem succ_congr (hP : T.Ready j P) (hβ : β < T.μ) {l l' : Fin T.mb} (hl : T.level l = j + 1)
    (hl' : T.level l' = j + 1) {a' : Input n T.modulus} (agree : ∀ i ∈ seen T P j β, a i = a' i) :
    succ T 𝒪 P j l β a = succ T 𝒪 P j l' β a' := by
  have : NeZero (q ^ (T.E (j + 1) + T.d)) := ⟨NeZero.ne _⟩
  rw [succ, succ, bind_fibre_single hP hβ hl (fun _ _ => rfl) _ (modulus_of_level hl),
    bind_fibre_single hP hβ hl' agree _ (modulus_of_level hl')]

/-- The mean of `U_β` over the leading elements of the batch is the probability for uniform queries. -/
private theorem ex_succ (hP : T.Ready j P) (ann : ∀ y ∈ P, q • a.tor y.2 = 0) {l₀ : Fin T.mb}
    (h₀ : T.level l₀ = j + 1) (hβ : β < T.μ) :
    ((uniformOnSet (T.fiber j (T.leads P β))).expectation fun κ => succ T 𝒪 P j l₀ β (a + κ)) =
      (T.idealBatch 𝒪 P β T.a).prob {s | T.Wins (j + 1) s} := by
  let φ : Input n T.modulus →+ Input n T.modulus := .mk' (Function.update · l₀ 0) fun x y => by
    simpa using Function.update_add x y l₀ 0 0
  have notMem : l₀ ∉ T.leads P β := by grind [hP.level_of_mem_leads l₀]
  have image : AddSubgroup.map φ (T.fiber j (insert l₀ (T.leads P β))) = T.fiber j (T.leads P β) := by
    refine le_antisymm ?_ fun x hx =>
      ⟨x, fibre_mono (Set.subset_insert ..) hx, Function.update_eq_self_iff.2 ((hx l₀).1 notMem).symm⟩
    rintro _ ⟨x, hx, rfl⟩ l
    obtain rfl | ne := eq_or_ne l l₀
    · simp [φ]
    · simpa [φ, ne] using hx l
  rw [← bind_batchLaw hP ann h₀ hβ le_rfl, uniformOnSet_bind (fibre_mono (S := {l₀}) (by simp)), PMF.pr_bind,
    ← PMF.map_hom_uniformOnSet (image ▸ (AddSubgroup.coe_map ..).symm), PMF.ex_map_eq]
  refine PMF.ex_congr fun κ _ => ?_
  simp only [← add_assoc]
  refine succ_congr hP hβ h₀ h₀ fun i h => ?_
  have ne : i ≠ l₀ := by grind [hP.level_le h]
  simp [φ, ne]

/-- With high probability `U = (U_1 + ⋯ + U_μ) / μ` is greater than `g/2`. -/
private theorem pr_sum_succ_le (h𝒪 : (T.δ₁ : ℝ) ≤ (goodLaw 𝒪).prob {y | ∃ z ∈ y.2.2, Hits T.bsq y.1 y.2.1 z})
    (hP : T.Ready j P) (ann : ∀ y ∈ P, q • a.tor y.2 = 0) {l₀ : Fin T.mb} (h₀ : T.level l₀ = j + 1) :
    (uniformOnSet (T.fiber j {l : Fin T.mb | j ≤ T.level l})).prob
      {e | ∑ β : Fin T.μ, succ T 𝒪 P j l₀ β (a + e) ≤ T.μ * (T.g / 2)} ≤ 1 / (40 * (T.js + 1)) := by
  refine le_trans (pr_sum_le_half (K := fun β : Fin T.μ => T.fiber j (T.leads P β))
    (fun β => fibre_mono fun l c => (hP.level_of_mem_leads l c).ge) (fun β β' ne e _ κ hκ => ?_)
    (mod_cast hP.valid.g_pos.le) (fun _ _ => PMF.pr_mem_Icc ..) fun β e he => ?_) hP.valid.exp_μ_le
  · refine succ_congr hP β.2 h₀ h₀ fun i h => ?_
    have notMem : i ∉ T.leads P β' := fun mem => h.elim (fun lt => lt.ne (hP.level_of_mem_leads i mem))
      fun mem' => ne (Fin.ext (hP.eq_of_mem_leads mem' mem))
    rw [← add_assoc, Pi.add_apply (a + e), (hκ i).1 notMem, add_zero]
  · simp only [← add_assoc]
    exact (le_pr_idealBatch h𝒪 hP β.2).trans_eq (ex_succ hP (hP.ann_add ann (fun _ => id) he) h₀ β.2).symm

/-! ## The σ-algebras `ℱ_j`

All variables are discrete, so that a probability given `ℱ_j` is a probability given an atom of `ℱ_j`. -/

variable (T) in
/-- The generators of `ℱ_j` other than the transcript: `𝐚_l` for the levels below `j`, `q^(E_j) 𝐚_l` for the level
`j`. -/
private noncomputable def generators (j : ℕ) (a : Input n T.modulus) : Input n T.modulus := fun l =>
  if T.level l < j then a l else if T.level l = j then q ^ T.E j • a l else 0

variable (T) in
/-- The distribution of the input given these generators. -/
private noncomputable def givenF (j : ℕ) (a : Input n T.modulus) : PMF (Input n T.modulus) :=
  (uniformLaw _).filter {a' | generators T j a' = generators T j a} ⟨a, rfl, by simp⟩

private theorem generators_eq_iff {m q : ℕ} {T : Tw n m q} {a : Input n T.modulus} {a' : Input n T.modulus} :
    generators T j a' = generators T j a ↔ a' - a ∈ T.fiber j {l : Fin T.mb | j ≤ T.level l} := by
  refine funext_iff.trans (forall_congr' fun l => ?_)
  rcases lt_trichotomy (T.level l) j with h | h | h
  · simp [generators, h, h.ne, sub_eq_zero]
  · simp [generators, h, smul_sub, sub_eq_zero]
  · simp [generators, h.le, h.ne', h.not_gt]

/-- P02, proof of Lemma 11.9: given `ℱ_j`, the elements of the levels above `j` are uniform, those of level `j` are
uniform in cosets of the elements that `q^(E_j)` annihilates, and all are independent. -/
private theorem givenF_eq {m : ℕ} {T : Tw n m q} {a : Input n T.modulus} :
    givenF T j a = (uniformOnSet (T.fiber j {l : Fin T.mb | j ≤ T.level l})).map (a + ·) := by
  simp only [givenF, generators_eq_iff]
  exact filter_uniformLaw_coset ..

/-! ## One level -/

open Classical in
/-- Each attempt succeeds with conditional probability `U = (U_1 + ⋯ + U_μ) / μ`. -/
private theorem pr_attempt (hP : T.Ready j P) {l₀ l : Fin T.mb} (h₀ : T.level l₀ = j + 1) (hl : T.level l = j + 1) {e}
    (he : e ∈ T.fiber j {l : Fin T.mb | T.level l = j + 1}) :
    (((uniformOnSet (T.fiber j {l})).bind fun κ => T.attLaw 𝒪 ((a + e + κ).read q ∘ T.lift (j + 1) l) P).map
      fun o => decide (T.Wins (j + 1) o.2)).prob {true} = (∑ β : Fin T.μ, succ T 𝒪 P j l₀ β a) / T.μ := by
  have : NeZero T.μ := ⟨hP.valid.μ_pos.ne'⟩
  have agree (β) (i) (h : i ∈ seen T P j β) : a i = (a + e) i := by
    rw [Pi.add_apply, (he i).1 (by grind [hP.level_le h]), add_zero]
  simp only [attLaw]
  rw [PMF.pr_map, PMF.bind_comm, uniformBelow_eq, PMF.bind_map, PMF.pr_bind, PMF.ex_uniform_eq_div, Fintype.card_fin]
  refine congrArg (· / _) (Finset.sum_congr rfl fun β _ => ?_)
  rw [succ_congr hP β.2 h₀ hl (agree β), succ, Function.comp, ← PMF.map_bind, PMF.pr_map]
  simp [Set.preimage]

section
variable (hP : T.Ready j P) (hlog : ∀ c ∈ T.reads log, c ∈ T.low j)
include hP hlog

/-- The attempts before the one for `l` do not read `𝐚_l`. -/
private theorem bind_levelLaw_concat {L : List (Fin T.mb)} {l : Fin T.mb} (lev : ∀ l ∈ L, T.level l = j + 1)
    (hl : T.level l = j + 1) (nl : l ∉ L) :
    ((uniformOnSet (T.fiber j {l : Fin T.mb | T.level l = j + 1})).bind fun e =>
      T.levelLaw 𝒪 ((a + e).read q) P (j + 1) log (L ++ [l])) =
    (uniformOnSet (T.fiber j {l : Fin T.mb | T.level l = j + 1})).bind fun e =>
      (T.levelLaw 𝒪 ((a + e).read q) P (j + 1) log L).bind fun s => (uniformOnSet (T.fiber j {l})).bind fun κ =>
        T.tryLaw 𝒪 ((a + e + κ).read q) P (j + 1) l s := by
  rw [uniformOnSet_bind (fibre_mono (S := {l}) (Set.singleton_subset_iff.2 hl))]
  refine congrArg _ (funext fun e => ?_)
  rw [PMF.bind_comm]
  refine PMF.bind_congr_support fun κ hκ => ?_
  rw [← add_assoc, levelLaw_concat]
  refine congrArg (PMF.bind · _) ((local_levelLaw lev).eq fun o ho c hc => read_add_of_tor_eq_zero ?_)
  refine tor_eq_zero_of_mem_fibre (mem_of_mem_support_uniformOnSet hκ) ?_
  rintro _ rfl
  obtain old | new := (lev_of_mem hP.valid ho).reads_low hP lev c hc
  exacts [(hlog c old _).1 (by omega), new.2 _ nl hl]

variable {l₀ : Fin T.mb} (h₀ : T.level l₀ = j + 1) {ν : PMF Bool}
include h₀

omit hlog in
private theorem map_tryLaw (hν : ν.prob {true} = (∑ β : Fin T.μ, succ T 𝒪 P j l₀ β a) / T.μ) {l : Fin T.mb}
    (hl : T.level l = j + 1) {e} (he : e ∈ T.fiber j {l : Fin T.mb | T.level l = j + 1}) {s : List T.Led × T.Log}
    (le : s.1.length ≤ T.target (j + 1)) :
    ((uniformOnSet (T.fiber j {l})).bind fun κ => T.tryLaw 𝒪 ((a + e + κ).read q) P (j + 1) l s).map (·.1.length) =
      ν.map fun b => min (T.target (j + 1)) (s.1.length + b.toNat) := by
  unfold tryLaw
  split_ifs with lt
  · rw [← PMF.ext_bool ((pr_attempt hP h₀ hl he).trans hν.symm), ← PMF.map_bind, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun o => ?_)
    by_cases win : T.Wins (j + 1) o.2 <;> simp [record, win] <;> omega
  · have full (b : Bool) : min (T.target (j + 1)) (s.1.length + b.toNat) = s.1.length := by omega
    simp only [PMF.bind_const, PMF.pure_map, full, PMF.map_const']

/-- The attempts for all indices of the level, whether or not the algorithm makes them, are independent. -/
private theorem map_levelLaw (hν : ν.prob {true} = (∑ β : Fin T.μ, succ T 𝒪 P j l₀ β a) / T.μ)
    {L : List (Fin T.mb)} (hL : L.Nodup) (lev : ∀ l ∈ L, T.level l = j + 1) :
    ((uniformOnSet (T.fiber j {l : Fin T.mb | T.level l = j + 1})).bind fun e =>
      T.levelLaw 𝒪 ((a + e).read q) P (j + 1) log L).map (·.1.length) =
      (ν.successes L.length).map (min (T.target (j + 1))) := by
  induction L using List.reverseRecOn with
  | nil =>
    simp only [levelLaw, PMF.foldlM_nil]
    simp [PMF.pure_map]
  | append_singleton L l ih =>
    have hl : T.level l = j + 1 := lev l (by simp)
    have nl : l ∉ L := fun h => (List.nodup_append.1 hL).2.2 l h l (by simp) rfl
    have lev' : ∀ l ∈ L, T.level l = j + 1 := fun l hl => lev l (List.mem_append_left _ hl)
    rw [bind_levelLaw_concat hP hlog lev' hl nl, List.length_append, List.length_singleton, map_min_successes,
      ← ih hL.of_append_left lev', PMF.bind_map, PMF.bind_bind, PMF.map_bind]
    refine PMF.bind_congr_support fun e he => ?_
    rw [PMF.map_bind]
    exact PMF.bind_congr_support fun s hs =>
      map_tryLaw hP h₀ hν hl (mem_of_mem_support_uniformOnSet he) (lev_of_mem hP.valid hs).length_le

end

omit [NeZero q] [NeZero m] in
private theorem exists_level (hT : T.Valid) (hj : j ≤ T.js) : ∃ l : Fin T.mb, T.level l = j + 1 := by
  have last : 0 < T.p'' := Nat.ceil_pos.2 (by positivity [hT.g_pos])
  have pos : 0 < (T.indices (j + 1)).length := by
    rw [hT.length_indices]
    grind [hT.p'_pos]
  obtain ⟨l, hl⟩ := List.exists_mem_of_length_pos pos
  exact ⟨l, mem_indices.1 hl⟩

/-- A level fails with small probability, given `ℱ_j`. -/
private theorem pr_levelLaw_le (h𝒪 : (T.δ₁ : ℝ) ≤ (goodLaw 𝒪).prob {y | ∃ z ∈ y.2.2, Hits T.bsq y.1 y.2.1 z})
    (hP : T.Ready j P) (ann : ∀ y ∈ P, q • a.tor y.2 = 0) (hlog : ∀ c ∈ T.reads log, c ∈ T.low j) :
    ((givenF T j a).bind fun a' => T.levelLaw 𝒪 (a'.read q) P (j + 1) log (T.indices (j + 1))).prob
      {o | o.1.length ≠ T.target (j + 1)} ≤ 1 / (40 * (T.js + 1)) + fewBd T j := by
  have μ0 : (0 : ℝ) < T.μ := mod_cast hP.valid.μ_pos
  obtain ⟨l₀, h₀⟩ := exists_level hP.valid hP.le
  have le : T.fiber j {l : Fin T.mb | T.level l = j + 1} ≤ T.fiber j {l : Fin T.mb | j ≤ T.level l} :=
    fibre_mono fun l (c : _ = _) => j.le_succ.trans c.ge
  rw [givenF_eq, PMF.bind_map, Function.comp_def, uniformOnSet_bind le]
  refine PMF.pr_bind_le_add (pr_sum_succ_le h𝒪 hP ann h₀) fewBd_nonneg fun e _ large => ?_
  rw [Set.mem_ofPred_eq, not_le] at large
  have hν := pr_attempt (𝒪 := 𝒪) (a := a + e) hP h₀ h₀ (zero_mem _)
  refine le_trans ?_ (pr_wins_le hP.valid hP.le (hν ▸ (le_div_iff₀' μ0).2 large.le))
  have law := map_levelLaw hP hlog h₀ hν (sorted_indices (j + 1)).nodup fun _ => mem_indices.1
  simp only [← add_assoc]
  refine (PMF.pr_map _ (fun o : List T.Led × T.Log => o.1.length) {c | c ≠ T.target (j + 1)}).ge.trans ?_
  rw [law, PMF.pr_map]
  exact PMF.pr_mono _ fun c ne => not_le.1 fun le => ne (min_eq_left le)

/-! ## All levels -/

omit [NeZero m] in
private theorem tor_eq_zero_of_low {k e c} (he : e ∈ T.fiber k {l : Fin T.mb | k ≤ T.level l}) (hc : c ∈ T.low k) :
    e.tor c = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_trichotomy (T.level l) k with h | h | h
  · ext
    simp [Input.el, (he l).1 h.not_ge]
  · obtain ⟨r, hr⟩ := (hc l).2 h
    rw [hr, mul_comm, mul_smul, ← Nat.cast_pow, natCast_zsmul, smul_el_eq_zero.2 ((he l).2 h), smul_zero]
  · simp [(hc l).1 h]

/-- The levels up to `k` read only the generators of `ℱ_k`. -/
private theorem runLaw_congr (hT : T.Valid) {k} (hk : k ≤ T.js) {a' : Input n T.modulus}
    (same : generators T k a' = generators T k a) : T.runLaw 𝒪 (a'.read q) k = T.runLaw 𝒪 (a.read q) k := by
  rw [← add_sub_cancel a a']
  refine local_runLaw.eq fun S hS c hc => read_add_of_tor_eq_zero ?_
  exact tor_eq_zero_of_low (generators_eq_iff.1 same) ((run_of_mem hT hS).reads_low hT (by omega) c hc)

/-- Level `k + 1` is run given `ℱ_k`, that is, given the generators and the transcript so far. -/
private theorem bind_runLaw_succ (hT : T.Valid) {k} (hk : k ≤ T.js) :
    ((uniformLaw (Input n T.modulus)).bind fun a => T.runLaw 𝒪 (a.read q) (k + 1)) =
      ((uniformLaw (Input n T.modulus)).bind fun a => (T.runLaw 𝒪 (a.read q) k).map (a, ·)).bind fun x =>
        (givenF T k x.1).bind fun a' => T.roundLaw 𝒪 (a'.read q) (k + 1) x.2 := by
  simp only [givenF_eq, PMF.bind_map _ (_ + ·), Function.comp_def]
  rw [PMF.bind_bind]
  conv_lhs => rw [← PMF.uniformOnSet_of_forall AddSubgroup.mem_top,
    uniformOnSet_bind (K := T.fiber k {l : Fin T.mb | k ≤ T.level l}) le_top,
    PMF.uniformOnSet_of_forall AddSubgroup.mem_top]
  refine congrArg _ (funext fun a => ?_)
  rw [PMF.bind_map, Function.comp_def, PMF.bind_comm]
  refine PMF.bind_congr_support fun e he => ?_
  rw [runLaw_succ,
    runLaw_congr (a := a) hT hk (generators_eq_iff.2 (by simpa using mem_of_mem_support_uniformOnSet he))]

section
variable (hT : T.Valid) (h𝒪 : (T.δ₁ : ℝ) ≤ (goodLaw 𝒪).prob {y | ∃ z ∈ y.2.2, Hits T.bsq y.1 y.2.1 z})
include hT h𝒪

/-- The union bound over the levels up to `k`. -/
private theorem pr_incomplete_le {k} (hk : k ≤ T.js + 1) :
    ((uniformLaw (Input n T.modulus)).bind fun a => T.runLaw 𝒪 (a.read q) k).prob {S | S.1 ≠ k} ≤
      ∑ j ∈ Finset.range k, (1 / (40 * (T.js + 1)) + fewBd T j) := by
  induction k with
  | zero => simp [runLaw, PMF.foldlM_nil, -List.foldlM_nil, PMF.prob]
  | succ k ih =>
    have before :
        ((uniformLaw (Input n T.modulus)).bind fun a => (T.runLaw 𝒪 (a.read q) k).map (a, ·)).prob {x | x.2.1 ≠ k} ≤
        ∑ j ∈ Finset.range k, (1 / (40 * (T.js + 1)) + fewBd T j) := by
      refine le_of_eq_of_le ?_ (ih (by omega))
      simp only [PMF.pr_bind, PMF.pr_map]
      rfl
    rw [bind_runLaw_succ hT (by omega), Finset.sum_range_succ]
    refine PMF.pr_bind_le_add before (by positivity [fewBd_nonneg (T := T) (j := k)]) fun x hx complete => ?_
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx
    obtain ⟨a, -, S, hS, rfl⟩ := hx
    have run := run_of_mem hT hS
    replace complete : S.1 = k := not_not.1 complete
    simp only [roundLaw, complete, ite_true]
    rw [← PMF.map_bind, PMF.pr_map]
    have level := pr_levelLaw_le h𝒪 (run.ready hT complete (by omega)) (run.ann hT complete (by omega))
      (run.reads_low hT (by omega))
    refine le_trans (PMF.pr_mono _ ?_) level
    exact fun o ho e => ho (by simp [close, e])

/-- P02 Lemma 11.9 (Success probability): the output is `⊥` with probability at most `3/40`. -/
theorem pr_output_none_le :
    ((uniformLaw (Input n T.modulus)).bind (T.kernel 𝒪)).prob {S | T.output S = none} ≤ 3 / 40 := by
  have inner : ∑ j ∈ Finset.range T.js, fewBd T j = T.js * (1 / (40 * (T.js + 1))) := by
    have value (j) (hj : j ∈ Finset.range T.js) : fewBd T j = 1 / (40 * (T.js + 1)) :=
      ite_eq_left (Finset.mem_range.1 hj)
    simp [Finset.sum_congr rfl value]
  calc _ ≤ ((uniformLaw (Input n T.modulus)).bind (T.kernel 𝒪)).prob {S | S.1 ≠ T.js + 1} := by
        refine PMF.pr_le_of_support fun S hS none complete => ?_
        obtain ⟨a, -, hS⟩ := (PMF.mem_support_bind_iff ..).1 hS
        obtain ⟨-, -, -, -, len⟩ := (run_of_mem hT hS).of_complete complete
        obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 (len.trans (ite_eq_right (by omega)))
        simp [output, complete, hy] at none
    _ ≤ _ := pr_incomplete_le hT h𝒪 le_rfl
    _ = (T.js + 1) * (1 / (40 * (T.js + 1))) + (T.js * (1 / (40 * (T.js + 1))) + 1 / 40) := by
        rw [Finset.sum_add_distrib, Finset.sum_range_succ (fewBd T), inner, fewBd, ite_eq_right (by omega)]
        simp
    _ ≤ (T.js + 1) * (1 / (40 * (T.js + 1))) + ((T.js + 1) * (1 / (40 * (T.js + 1))) + 1 / 40) := by
        gcongr
        linarith
    _ = _ := by
        field

end

/-- Lemma 11.9, with the records in the place of the transcript. -/
private theorem isCombining_kernel (hT : T.Valid)
    (h𝒪 : (T.δ : ℝ) ≤ 𝒪.success (SISIn n m q (coprimeSet m q T.bsq)) (uniformLaw _)) :
    ∃ per, IsCombining T.width √T.hsq (q * T.ϱ₀) T.rs (9 / 10) (T.kernel 𝒪) T.output per := by
  obtain ⟨per, periods⟩ := exists_periods (𝒪 := 𝒪) hT
  have hq : (1 : ℝ) ≤ q := mod_cast NeZero.pos q
  have hr : (1 : ℝ) ≤ T.ϱ₀ := mod_cast hT.one_le_ϱ₀
  have success : 9 / 10 ≤ (((uniformLaw _).bind (T.kernel 𝒪)).map T.output).prob {o | o ≠ none} := by
    have failure := pr_output_none_le (𝒪 := 𝒪) hT (le_trans (by simp [δ₁]) (le_pr_goodLaw h𝒪))
    rw [PMF.pr_map, show T.output ⁻¹' {o | o ≠ none} = {S | T.output S = none}ᶜ from rfl, PMF.pr_compl]
    linarith
  refine ⟨per, {
    sound := fun a S hS c e => (run_of_mem hT hS).sound hT e
    basis := fun a S hS ne => ?_
    inv := fun a S hS ne => ?_
    complete := success
    one_le_h := one_le_sqrt.2 (mod_cast hT.one_le_hsq)
    one_le := one_le_mul_of_one_le_of_one_le hq hr
    rs_pos := ?_
    rs_le_one := div_le_one_of_le₀ (one_le_pow₀ (mod_cast NeZero.pos q)) (by positivity)
    delta_mem := by norm_num
    le_mul := fun l => mod_cast hT.le_modulus_mul l
    rs_le := fun l => (hT.width_mem l).1
    r_le := fun l => (hT.width_mem l).2
    unit := fun a S hS c e i ne _ => ?_ }⟩
  · obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 ne
    have h := periods a S hS w e
    exact ⟨h.indep, h.gsMax_le, h.integral⟩
  · obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 ne
    exact (periods a S hS w e).invariant
  · unfold rs
    positivity [NeZero.pos q]
  · obtain ⟨i₀, inner⟩ := (periods a S hS c e).inner
    rw [inner] at ne ⊢
    split_ifs at ne ⊢ <;> simp at ne ⊢

/-- A combining procedure, with other transcripts `f τ` from which the former ones are recovered. -/
private theorem isCombining_map {m : ℕ} {q : Fin m → ℕ} [∀ l, NeZero (q l)] {Tr Tr' : Type} {r h ϱ rs δ}
    {K : Input n q → PMF Tr} {res per} (hK : IsCombining r h ϱ rs δ K res per) {f : Tr → Tr'} {g : Tr' → Tr}
    (back : ∀ a, ∀ τ ∈ (K a).support, g (f τ) = τ) :
    IsCombining r h ϱ rs δ (fun a => (K a).map f) (res ∘ g) (per ∘ g) := by
  have whole {a τ'} (h : τ' ∈ ((K a).map f).support) : g τ' ∈ (K a).support ∧ f (g τ') = τ' := by
    obtain ⟨τ, hτ, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    rw [back a τ hτ]
    exact ⟨hτ, rfl⟩
  have weight (a) {τ'} (e : f (g τ') = τ') : (K a).map f τ' = K a (g τ') := by
    classical
    rw [PMF.map_apply, tsum_eq_single (g τ'), ite_eq_left e.symm]
    refine fun τ ne => ite_eq_right_iff.2 fun e' => by_contra fun mem => ne ?_
    rw [e', back a τ mem]
  have outputs : ((uniformLaw _).bind fun a => (K a).map f).map (res ∘ g) = ((uniformLaw _).bind K).map res := by
    simp only [PMF.map_bind, PMF.map_comp]
    exact congrArg _ (funext fun a => PMF.map_congr_support fun τ hτ => congrArg res (back a τ hτ))
  exact { hK with
    sound := fun a τ hτ => hK.sound a _ (whole hτ).1
    basis := fun a τ hτ => hK.basis a _ (whole hτ).1
    inv := fun a₀ τ hτ ne a a' v x hx tr => by
      rw [weight a (whole hτ).2, weight a' (whole hτ).2, hK.inv a₀ _ (whole hτ).1 ne a a' v x hx tr]
    complete := outputs ▸ hK.complete
    unit := fun a τ hτ => hK.unit a _ (whole hτ).1 }

/-- P02 Lemma 11.9; `K a` is the distribution of the transcript, which determines the output `res`. -/
theorem isCombining (hT : T.Valid) (h𝒪 : (T.δ : ℝ) ≤ 𝒪.success (SISIn n m q (coprimeSet m q T.bsq)) (uniformLaw _)) :
    ∃ K res per, (∀ a, ((T.text (units q) a).logged []).Dist (idealLaws n 𝒪) ((K a).map fun τ => (res τ, τ))) ∧
      IsCombining T.width √T.hsq (q * T.ϱ₀) T.rs (9 / 10) K res per := by
  obtain ⟨per, combining⟩ := isCombining_kernel hT h𝒪
  obtain ⟨calls, back, logs⟩ := exists_calls (𝒪 := 𝒪) hT
  refine ⟨_, _, _, fun a => (logs a).1.congr ?_, isCombining_map combining fun a => (logs a).2⟩
  rw [PMF.map_comp]
  exact PMF.map_congr_support fun S hS => by simp [(logs a).2 S hS]

instance : Countable (History (SisIdeal n m q)) :=
  have answers : ∀ c, Countable ((SisIdeal n m q).Answer c) := by
    rintro ((_ | _) | _)
    exacts [inferInstanceAs (Countable ℕ), inferInstanceAs (Countable (QVec n)),
      inferInstanceAs (Countable (Option (Fin m → ℤ)))]
  have calls : Countable (SisIdeal n m q).Query :=
    inferInstanceAs (Countable ((ℕ ⊕ List (QVec n) × ℚ × QVec n) ⊕ (Fin n → Fin m → ZMod q)))
  inferInstance

/-- Lemma 11.9, for the distribution of the output. -/
theorem isCombining_output (hT : T.Valid)
    (h𝒪 : (T.δ : ℝ) ≤ 𝒪.success (SISIn n m q (coprimeSet m q T.bsq)) (uniformLaw _)) :
    ∃ (K : _ → PMF (History (SisIdeal n m q))) (res per : _),
      (∀ a, (T.text (units q) a).Dist (idealLaws n 𝒪) ((K a).map res)) ∧
      IsCombining T.width √T.hsq (q * T.ϱ₀) T.rs (9 / 10) K res per := by
  obtain ⟨K, res, per, logs, combining⟩ := isCombining hT h𝒪
  refine ⟨K, res, per, fun a f => ?_, combining⟩
  rw [← wp_logged (Laws.good _ 0) 0 f [], logs a, PMF.tsum_map_mul, PMF.tsum_map_mul]

end QL.P02.Tw
