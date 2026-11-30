/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LM09.Embed
import QL.Data.ZModule.Vectors
import QL.Cited.LM09.Poly
public import QL.Algo.Lattice.Basis.Poly
import QL.Cited.GMSS99.Svp
public import QL.Algo.Problems.Det
import QL.Lattice.Euclid.Short.Minima
import QL.Poly.Tactic.Reuse.Keep
public import QLStatement.Base.Tie.Party.Unfold
import QL.Text.Party.Unfold

/-! # [LM09], Lemmas 1, 5, Corollaries 1, 2, Theorems 1, 2: the reductions are correct and run in polynomial time -/

public section

namespace QL.LM09

open Common Alg Euclid

section
variable {d n g k : ℕ} {α γ r : ℝ} {x : RatMatrix d n × RatVector d} {B : RatMatrix d n} {F : Frame d n}
  {t : RatVector d}

/-- Decoding on the lattice of `B`, for targets within the distance `r`. -/
@[expose] def decodeOn (B : RatMatrix d n) (r : ℝ) : Search (RatVector d) fun _ => RatVector d :=
  ⟨fun t => Metric.infDist (toSpace t) (latticeOf B) ≤ r, fun t => (CVPIn n 1 d).IsSolution (B, t)⟩

section
variable {I O β γ' : Type} {A : Search I fun _ => O} {m : ℕ} {P : β → Prop}

/-- A first text makes no call and returns `a`. -/
private theorem det_tick_silent {s : Alg (askSig I fun _ => O) γ'} {k : γ' → Alg (askSig I fun _ => O) β} {e a}
    (silent : Meets ⊤ ⊤ s 0 e (· = a)) (next : Det (k a) A m P) : Det (tick.bind fun _ => s.bind k) A m P :=
  .tick (by simpa using (Det.of_sure (m := 0) silent.sure).bind fun _ _ e => e ▸ next)

end

private theorem event_roundsOn : (roundsOn B F k t).Event := by
  induction k generalizing t with
  | zero => trivial
  | succ k ih => exact Event.subst trivial fun _ => ih

private theorem costs_selfVia {x τ : ℕ} :
    Costs ⊤ ⊤ (fun _ => x) τ (selfVia B (frameOf B) t) (shiftCount d n * (x + τ) + (n + 3) * τ) ⊤ :=
  ((meets_estimateOn.costs x τ).bind_eq (.step_bind ((costs_cands fun _ _ => trivial).finish
    fun _ _ => .step trivial))).tick.le (le_of_eq (by rw [length_shifts]; ring))

/-- [LM09] Corollary 1, the number of calls. -/
theorem queries_roundsOn : Queries (roundsOn B (frameOf B) k t) ⊤ (shiftCount d n ^ k) := by
  induction k generalizing t with
  | zero => exact (Spends.call trivial).imp fun _ _ => trivial
  | succ k ih => exact (costs_selfVia.subst fun _ _ => ih).le (by simp [pow_succ'])

/-- The rounds end whatever the oracle answers. -/
theorem unfolds_roundsOn : (roundsOn B (frameOf B) k t).Unfolds ⊤ ((roundsOn B (frameOf B) k t).unfold ⊤) := by
  have bounded : ∃ T, ∀ t, Costs ⊤ ⊤ 1 1 (roundsOn B (frameOf B) k t) T ⊤ := by
    induction k with
    | zero => exact ⟨1, fun t => (Spends.call trivial).imp fun _ _ => trivial⟩
    | succ k ih => exact ih.elim fun T le => ⟨_, fun t => costs_selfVia.subst fun q _ => le q⟩
  obtain ⟨T, le⟩ := bounded
  exact unfolds_unfold (fun _ => ⟨none, trivial⟩) (ne_top_of_le_ne_top (ENNReal.natCast_ne_top T) (le t).events)

/-- [LM09] Corollary 2: the number of calls, which are on the given basis. -/
theorem queries_selfRounds (h : HasIndependentColumns x.1) :
    Queries (selfRounds k x) (·.1 = x.1) (shiftCount d n ^ k) :=
  .tick (r := _ ^ _) ((meets_prepare h).calls.first fun _ e => e ▸
    .le (.subst_mul queries_roundsOn fun _ _ => .imp (.call (by rfl)) fun _ _ => trivial) (mul_one _).le)

private theorem queries_embedVia (h : HasIndependentColumns B) :
    Queries (embedVia B (frameOf B) t) HasIndependentColumns (d * n + 1) :=
  .tick (meets_estimateOn.calls.first fun _ e => e ▸ .step_bind
    (((costs_cands fun _ hμ => isBasis_embed h (pos_of_mem_radii hμ).ne').le (by simpa using length_radii_le _)).finish
      fun _ _ => .step trivial))

/-- [LM09] Theorem 1, the calls. -/
theorem queries_bddUnique (h : HasIndependentColumns x.1) :
    Queries (bddUnique x) HasIndependentColumns (shiftCount d n * (d * n + 1)) :=
  .tick (r := _ * _) ((meets_prepare h).calls.first fun _ e => e ▸
    (queries_roundsOn.subst_mul fun _ _ => queries_embedVia h).le (by rw [pow_one]))

theorem queries_bddVia (h : HasIndependentColumns x.1) :
    Queries (bddVia x) HasIndependentColumns (shiftCount d n * (d * n + 1)) :=
  ((queries_bddUnique h).subst_mul fun _ hC => (Spends.call hC).finish fun _ _ => .step trivial).le (mul_one _).le

variable (g B) in
/-- [LM09] Theorem 2, the calls. -/
theorem queries_usvpVia : Queries (usvpVia g B) (fun y => ∃ x ∈ pairs n (nextPrime g), y = coset B (nextPrime g) x)
    (n * (2 * g + 1)) := by
  refine .tick (r := n * (2 * g + 1))
    (.step_bind (.step_bind (.finish (P := ⊤) (.finish (.le (costs_cands (q := id) (x := 1) fun _ mem =>
    have ⟨j, hj, e⟩ := List.mem_map.1 mem; ⟨j, hj, e.symm⟩) ?_) fun _ _ => .step trivial) fun _ _ => .step trivial)))
  rw [List.length_map, length_pairs, add_zero, add_zero, mul_one]
  have := (nextPrime_spec g).2.2
  gcongr
  omega

private theorem closest_sol {l : List (RatVector d)} (hl : ∀ v ∈ l, toSpace v ∈ latticeOf x.1) {v} (hv : v ∈ l)
    (sol : (CVPIn n 1 d).IsSolution x v) : ∃ y ∈ closest x.2 l, (CVPIn n 1 d).IsSolution x y :=
  have ⟨y, e, mem, le⟩ := exists_closest_list x.2 hv
  ⟨y, e, hl y mem, le.trans sol.2⟩

private theorem sure_selfVia : (selfVia B F t).Sure ⊤ fun o => ∀ v ∈ o, toSpace v ∈ latticeOf B :=
  .bind (P := ⊤) (fun _ _ => trivial) fun _ _ => .bind (P := ⊤) (fun _ _ => trivial) fun _ _ =>
    .step_bind (sure_cands.bind fun _ hl => .step fun v hv =>
      have ⟨_, _, _, _, e⟩ := hl.1 v (List.argmin_mem hv)
      (member_eq_some.1 e).2)

theorem sure_bddVia : (bddVia x).Sure ⊤ fun o => ∀ v ∈ o, toSpace v ∈ latticeOf x.1 :=
  have unique : (bddUnique x).Sure ⊤ fun o => ∀ v ∈ o, toSpace v ∈ latticeOf x.1 :=
    .bind (P := ⊤) (fun _ _ => trivial) fun _ _ => .bind (P := ⊤) (fun _ _ => trivial) fun _ _ =>
      (sure_selfVia.subst fun _ _ _ => trivial).subst fun _ _ _ => trivial
  unique.subst fun _ _ _ => trivial

theorem asks_usvpVia (h : HasIndependentColumns B) : (usvpVia g B).Asks ⊤ (HasIndependentColumns ·.1) :=
  (queries_usvpVia g B).asks.mono fun _ ⟨j, _, e⟩ => e ▸ isBasis_coset h (nextPrime_spec g).1.ne_zero j

/-- The calls are on pairs `(Λ', x)` with `Λ' ⊆ Λ` and `x ∈ Λ`. -/
theorem asks_inside : (usvpVia g B).Asks ⊤ fun y => latticeOf y.1 ≤ latticeOf B ∧ toSpace y.2 ∈ latticeOf B :=
  (queries_usvpVia g B).asks.mono fun _ ⟨x, _, e⟩ => e ▸ ⟨GMSS99.latP_scaleCol_le B x.1 (nextPrime g),
    mem_latP.2 ⟨_, (GMSS99.mulVec_ratV_single B x.1 x.2).symm⟩⟩

private theorem one_le_rank (hx : (BDDIn n α d).IsInstance x) : 1 ≤ n := not_lt.1 fun h0 => by
  have lt := hx.2
  rw [lam_of_rk_lt (isLat_latP x.1) (hx.1.rk_latP.trans_lt h0), mul_zero] at lt
  exact lt.not_ge (distanceTo_nonneg ..)

/-- [LM09] Lemma 1, from `uSVP_γ` to `uSVP'_γ`; the other direction is the identity. -/
theorem det_unique (inst : (uSVPIn n γ d).IsInstance B) :
    Det (unique B) (uSVP' n γ d) 1 fun o => ∃ v ∈ o, (uSVPIn n γ d).IsSolution B v :=
  (Det.ask (B := uSVP' n γ d) inst).last fun _ ⟨_, hw, sol⟩ => ⟨_, Option.mem_map_of_mem _ hw, primitive_sol inst sol⟩

private theorem factor_pos (h : HasIndependentColumns B) (hn : 1 ≤ n) : 0 < √(1 - 1 / (2 * d : ℝ)) := by
  have one_le : (1 : ℝ) ≤ d := mod_cast hn.trans h.le
  have half : 1 / (2 * d : ℝ) ≤ 1 / 2 := by gcongr; linarith
  exact Real.sqrt_pos.2 (by linarith)

/-- [LM09] Lemma 5 for distances `r = α λ₁ < λ₁/2`, where `BDD'` is `BDD` (the trivial case of Lemma 2); only one answer
matters. -/
theorem det_selfVia (h : HasIndependentColumns B) (hn : 1 ≤ n) (hr : r < successiveMinimum (latticeOf B) 1 / 2)
    (ht : (decodeOn B r).IsInstance t) :
    Det (selfVia B (frameOf B) t) (decodeOn B (√(1 - 1 / (2 * d)) * r)) 1 fun o =>
      ∃ v ∈ o, (CVPIn n 1 d).IsSolution (B, t) v := by
  obtain ⟨v, hv, closest⟩ := exists_closest_pt B (toSpace t)
  obtain ⟨t', ht', near⟩ := exists_shift h closest hn (approx_mem h hn t)
  have nearer : ‖toSpace v - toSpace t'‖ ≤ √(1 - 1 / (2 * d)) * r :=
    calc _ ≤ √(1 - 1 / (2 * d)) * ‖toSpace v - toSpace t‖ :=
          le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt (Real.sqrt_pos.1 (factor_pos h hn)).le]) (by positivity)
      _ ≤ √(1 - 1 / (2 * d)) * r := by gcongr; exact closest.trans_le ht
  have below_half : ‖toSpace v - toSpace t'‖ < successiveMinimum (latticeOf B) 1 / 2 :=
    (nearer.trans (mul_le_of_le_one_left ((distanceTo_nonneg ..).trans ht) (Real.sqrt_le_one.2 (by simp)))).trans_lt hr
  have inst : (decodeOn B (√(1 - 1 / (2 * d)) * r)).IsInstance t' := (distanceTo_le hv _).trans nearer
  refine det_tick_silent meets_estimateOn (.step ((Det.cands_one (q := id) ht' inst).last fun l hl => ?_))
  obtain ⟨w, hw, mem⟩ := hl.2
  obtain rfl := toSpace_injective (closest_unique hv hw.1 below_half (hw.2.trans_eq (one_mul _)))
  exact closest_sol (x := (B, t)) (fun u hu => have ⟨_, _, _, e⟩ := hl.1 u hu; (member_eq_some.1 e).2)
    (mem w (member_eq_some.2 ⟨rfl, hv⟩)) ⟨hv, closest.trans_le (one_mul _).ge⟩

/-- [LM09] Corollaries 1 and 2 below `λ₁/2`, in `k` rounds on one lattice; only one answer matters. -/
theorem det_roundsOn (h : HasIndependentColumns B) (hn : 1 ≤ n) (hr : r < successiveMinimum (latticeOf B) 1 / 2)
    (ht : (decodeOn B r).IsInstance t) :
    Det (roundsOn B (frameOf B) k t) (decodeOn B (√(1 - 1 / (2 * d)) ^ k * r)) 1 fun o =>
      ∃ v ∈ o, (CVPIn n 1 d).IsSolution (B, t) v := by
  induction k generalizing t r with
  | zero => simpa [roundsOn, decodeOn] using Det.ask (B := decodeOn B r) ht
  | succ k ih =>
    rw [pow_succ, mul_assoc]
    exact (det_selfVia h hn hr ht).subst (m' := 1) fun _ => ih
      ((mul_le_of_le_one_left ((distanceTo_nonneg ..).trans ht) (Real.sqrt_le_one.2 (by simp))).trans_lt hr)

/-- The same for an instance of `BDD_α`, `α ≤ 1/2`: the calls are instances of `BDD` with a smaller factor. -/
private theorem det_roundsOn_subst {I O : Type} {A : Search I fun _ => O} {s} (hα : α ≤ 1 / 2)
    (hx : (BDDIn n α d).IsInstance x) (call : ∀ t, (BDDIn n (√(1 - 1 / (2 * d)) ^ k * α) d).IsInstance (x.1, t) →
      Det (s t) A 1 fun o => ∃ v ∈ o, (CVPIn n 1 d).IsSolution (x.1, t) v) :
    Det ((roundsOn x.1 (frameOf x.1) k x.2).subst s) A 1 fun o => ∃ v ∈ o, (BDDIn n α d).IsSolution x v := by
  have pos := factor_pos hx.1 (one_le_rank hx)
  have half : Metric.infDist (toSpace x.2) (latticeOf x.1) < successiveMinimum (latticeOf x.1) 1 / 2 :=
    hx.2.trans_le (by nlinarith [lam_nonneg (latticeOf x.1) 1])
  refine (det_roundsOn hx.1 (one_le_rank hx) half le_rfl).subst (m' := 1) fun t ht => call t ⟨hx.1, ht.trans_lt ?_⟩
  rw [mul_assoc]
  gcongr
  exact hx.2

/-- The reduction of [LM09] Corollary 2 for `α ≤ 1/2`: from `BDD_α` to `BDD_(α (1 - 1/d)^c)` in `6 c` rounds. -/
theorem det_selfRounds {c : ℕ} (hd : 2 ≤ d) (hα : α ≤ 1 / 2) (hx : (BDDIn n α d).IsInstance x) :
    Det (selfRounds (6 * c) x) (BDDIn n (α * (1 - 1 / d) ^ c) d) 1 fun o => ∃ v ∈ o, (BDDIn n α d).IsSolution x v := by
  have two_le : (2 : ℝ) ≤ d := mod_cast hd
  have inv_pos : (0 : ℝ) < 1 / d := by positivity
  have inv_le : (1 : ℝ) / d ≤ 1 / 2 := by gcongr
  have pos : 0 ≤ α := (pos_of_mul_pos_left ((distanceTo_nonneg ..).trans_lt hx.2) (lam_nonneg ..)).le
  have six_rounds : √(1 - 1 / (2 * d : ℝ)) ^ 6 ≤ 1 - 1 / d := by
    rw [show (1 : ℝ) / (2 * d) = 1 / d / 2 by ring, show 6 = 2 * 3 from rfl, pow_mul, Real.sq_sqrt (by linarith)]
    nlinarith [mul_pos inv_pos inv_pos, mul_pos inv_pos (mul_pos inv_pos inv_pos)]
  refine det_tick_silent (meets_prepare hx.1) (det_roundsOn_subst hα hx fun q hq =>
    Det.ask (B := BDDIn n _ d) ⟨hq.1, hq.2.trans_le ?_⟩)
  rw [pow_mul, mul_comm α]
  gcongr

/-- The proof of Theorem 1 up to the application of Corollary 2; only one answer matters. -/
theorem det_embedVia (hγ : 1 ≤ γ) (hx : (BDDIn n (√(1 - 1 / (2 * d)) * (1 / (2 * γ))) d).IsInstance x) :
    Det (embedVia x.1 (frameOf x.1) x.2) (uSVPIn (n + 1) γ (d + 1)) 1 fun o =>
      ∃ v ∈ o, (CVPIn n 1 d).IsSolution x v := by
  have h : HasIndependentColumns x.1 := hx.1
  have hn := one_le_rank hx
  have estimated := approx_mem h hn x.2
  by_cases zero : approx x.1 x.2 = 0
  · obtain ⟨v, hv, closest⟩ := exists_closest_pt x.1 (toSpace x.2)
    obtain rfl : v = x.2 := toSpace_injective (sub_eq_zero.1 (norm_le_zero_iff.1
      (closest.trans_le (estimated.1.trans_eq (mod_cast zero)))))
    refine .of_sure
      (.bind (P := ⊤) (fun _ _ => trivial) fun _ _ => (meets_estimateOn (ok := ⊤)).sure.bind fun _ e => e ▸
        .step_bind (.bind (P := ⊤) (fun _ _ => trivial) fun _ _ => .step ?_))
    exact ⟨x.2, ite_eq_left zero, hv, closest.trans_le (one_mul _).ge⟩
  have pos : 0 < Metric.infDist (toSpace x.2) (latticeOf x.1) := (distanceTo_nonneg ..).lt_of_ne' fun e => by
    obtain ⟨lower, upper⟩ := estimated
    rw [e] at lower upper
    exact zero (mod_cast (upper.trans_eq (mul_zero _)).antisymm lower)
  obtain ⟨μ, hμ, inst, v, sol, good⟩ := exists_good_embed hγ hx hn pos estimated
  refine det_tick_silent meets_estimateOn (.step ((Det.cands_one hμ inst).last fun l hl => ?_))
  obtain ⟨w, hw, mem⟩ := hl.2
  rw [ite_eq_right zero]
  exact closest_sol (fun u hu => have ⟨_, _, _, e⟩ := hl.1 u hu; (member_eq_some.1 e).2) (mem v (good w hw)) sol

/-- [LM09] Theorem 1; only one answer matters. -/
theorem det_bddUnique (hγ : 1 ≤ γ) (hx : (BDDIn n (1 / (2 * γ)) d).IsInstance x) :
    Det (bddUnique x) (uSVPIn (n + 1) γ (d + 1)) 1 fun o => ∃ v ∈ o, (BDDIn n (1 / (2 * γ)) d).IsSolution x v :=
  det_tick_silent (meets_prepare hx.1) (det_roundsOn_subst (by gcongr; linarith) hx fun t ht =>
    det_embedVia (x := (x.1, t)) hγ (pow_one √_ ▸ ht))

/-- [LM09] Theorem 1 with Lemma 1. -/
theorem det_bddVia (hγ : 1 ≤ γ) (hx : (BDDIn n (1 / (2 * γ)) d).IsInstance x) :
    Det (bddVia x) (uSVP' (n + 1) γ (d + 1)) 1 fun o => ∃ v ∈ o, (BDDIn n (1 / (2 * γ)) d).IsSolution x v :=
  (det_bddUnique hγ hx).subst (m' := 1) fun _ => det_unique

/-- The same with an oracle for `SVP_γ`, which is one for `uSVP'_γ`. -/
theorem det_bddVia_svp (hγ : 1 ≤ γ) (hx : (BDDIn n (1 / (2 * γ)) d).IsInstance x) :
    Det (bddVia x) (SVPIn (n + 1) γ (d + 1)) 1 fun o => ∃ v ∈ o, (BDDIn n (1 / (2 * γ)) d).IsSolution x v :=
  fun S L s ε hs => det_bddVia hγ hx S L s ε fun q hq => hs q hq.1

/-- [LM09] Theorem 2; only one answer matters. -/
theorem det_usvpVia (hγ : 0 < γ) (hg : γ < g + 1) (hB : (uSVPIn n γ d).IsInstance B) :
    Det (usvpVia g B) (BDDIn n (1 / γ) d) 1 fun o => ∃ v ∈ o, (uSVPIn n γ d).IsSolution B v := by
  obtain ⟨hp, lt, -⟩ := nextPrime_spec g
  obtain ⟨j, hj, inst, good⟩ := exists_good_coset hγ hp (hg.trans_le (mod_cast lt)) hB
  refine .tick (.step (.step ((Det.cands_one (q := id) (List.mem_map_of_mem hj) inst).record.last fun l hl => ?_)))
  obtain ⟨v, hv, mem⟩ := hl.2
  obtain ⟨w, hw, sol⟩ := good v hv
  obtain ⟨y, e, listed, le⟩ := exists_shortest_list (mem w hw)
  obtain ⟨_, asked, _, origin⟩ := hl.1 y listed
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 asked
  exact ⟨y, e, (uncoset_mem origin).1, (uncoset_mem origin).2, le.trans sol.2.2⟩

end

variable {Γ : Ctx} {d n g : Γ.ι → ℕ}

theorem brisk_unique {B : ∀ i, RatMatrix (d i) (n i)} {ans : ∀ i, AllowedAnswers (vecSig (d i) (n i))}
    (short : Short Γ (fun _ => HasIndependentColumns) ans) (hB : Poly Γ B) (h : ∀ i, HasIndependentColumns (B i)) :
    Brisk Γ ans fun i => unique (B i) := by
  have hn := PolyEnum.of_isBasis hB h
  have hd := hB.enum_of_matrix
  exact (short.ask hB h).bind (.step _ (by poly [primitive]))

variable {x : ∀ i, RatMatrix (d i) (n i) × RatVector (d i)}

/-- A candidate lies in the list that the line has recorded. -/
private theorem mem_of_step {S : Interface} {ans : AllowedAnswers S} {α : Type} [Enc α] {line} {l l' : List α} {a : α}
    (out : (Alg.step line l).Out ans l') (mem : a ∈ l') : a ∈ l := out_step.1 out ▸ mem

section
variable {B : ∀ i, RatMatrix (d i) (n i)} {t : ∀ i, RatVector (d i)} (hn : PolyFin Γ n) (hB : Poly Γ B)
  (h : ∀ i, HasIndependentColumns (B i)) (frame : Poly Γ fun i => frameOf (B i)) (lattice : Poly Γ fun i => qlat (B i))
  (ht : Poly Γ t)
include hn hB h frame lattice ht

private theorem brisk_selfVia {ans : ∀ i, AllowedAnswers (pointSig (d i))} (short : Short Γ ⊤ ans) :
    Brisk Γ ans fun i => selfVia (B i) (frameOf (B i)) (t i) := by
  have estimated : Brisk Γ ans _ := brisk_estimateOn hn hB h ht frame
  refine .bind .tick (.bind estimated.weaken (.bind (.step _ (by poly)) (.bind ?_ (.step _ (by poly)))))
  exact short.weaken.weaken.weaken.cands .var (.resize_small .var
    (small_shift (by poly) Poly.var.weaken.weaken ht.weaken⁺) fun p => mem_of_step p.1.2.2 p.2.2)
    (fun _ _ _ => trivial) (poly_member hB.weaken⁺ lattice.weaken⁺ .var)

/-- [LM09] Corollary 1, the running time; the lattice has been prepared. -/
theorem brisk_roundsOn (k : ℕ) {ans : ∀ i, AllowedAnswers (pointSig (d i))} (short : Short Γ ⊤ ans) :
    Brisk Γ ans fun i => roundsOn (B i) (frameOf (B i)) k (t i) := by
  induction k generalizing Γ with
  | zero => exact short.ask ht fun _ => trivial
  | succ k ih =>
    have inner :=
      ih (Γ := Γ.ext (fun i => RatVector (d i)) ⊤) hn.weaken hB.weaken (fun _ => h _) frame.weaken lattice.weaken
      .var short.weaken
    exact brisk_subst (brisk_selfVia hn hB h frame lattice ht (.out inner.feas)) (fun _ _ _ => trivial) inner
      fun _ _ => event_roundsOn

private theorem brisk_embedVia {ans : ∀ i, AllowedAnswers (vecSig (d i + 1) (n i + 1))}
    (short : Short Γ (fun _ => HasIndependentColumns) ans) :
    Brisk Γ ans fun i => embedVia (B i) (frameOf (B i)) (t i) := by
  have estimated : Brisk Γ ans _ := brisk_estimateOn hn hB h ht frame
  refine .bind .tick (.bind estimated.weaken (.bind (.step _ (by poly)) (.bind ?_ (.step _ (by poly)))))
  refine short.weaken.weaken.weaken.cands .var (poly_embed (by poly) (by poly) (by poly) (.resize_small .var
    (small_radius (by poly) (by poly) Poly.var.weaken.weaken)
    fun p => mem_of_step p.1.2.2 p.2.2))
    (fun p _ hμ => isBasis_embed (h _) (pos_of_mem_radii (out_step.1 p.2.2 ▸ hμ)).ne')
    (poly_unembed hB.weaken⁺ lattice.weaken⁺ ht.weaken⁺ .var)

end

theorem brisk_selfRounds (k : ℕ) {ans : ∀ i, AllowedAnswers (decSig (d i) (n i))}
    (short : Short Γ (fun _ q => HasIndependentColumns q.1) ans) (hx : Poly Γ x)
    (h : ∀ i, HasIndependentColumns (x i).1) :
    Brisk Γ ans fun i => selfRounds k (x i) := by
  have hn := PolyEnum.of_isBasis hx.fst h
  have lattice := poly_qlat hn hx.fst
  suffices prepared : Brisk Γ ans fun i => (prepare (x i).1).bind fun F => (roundsOn (x i).1 F k (x i).2).subst fun t =>
      .ask (S := decSig (d i) (n i)) ((x i).1, t) from .bind .tick prepared.weaken
  keep frame : Poly Γ fun i => frameOf (x i).1 := brisk_prepare hn hx.fst h, fun i => sure_prepare (h i)
  have call : Brisk (Γ.ext (fun i => RatVector (d i)) ⊤) (fun p => ans p.1) fun p =>
      .ask (S := decSig (d p.1) (n p.1)) ((x p.1).1, p.2.1) := short.weaken.ask (hx.fst.weaken.mk .var) fun _ => h _
  exact brisk_subst (brisk_roundsOn hn hx.fst h frame lattice hx.snd k (.out call.feas)) (fun _ _ _ => trivial) call
    fun _ _ => trivial

variable {ans : ∀ i, AllowedAnswers (vecSig (d i + 1) (n i + 1))} (short : Short Γ (fun _ => HasIndependentColumns) ans)
  (hx : Poly Γ x) (h : ∀ i, HasIndependentColumns (x i).1)
include short hx h

theorem brisk_bddUnique : Brisk Γ ans fun i => bddUnique (x i) := by
  have hn := PolyEnum.of_isBasis hx.fst h
  have lattice := poly_qlat hn hx.fst
  suffices prepared : Brisk Γ ans fun i => (prepare (x i).1).bind fun F =>
      (roundsOn (x i).1 F 1 (x i).2).subst (embedVia (x i).1 F) from .bind .tick prepared.weaken
  keep frame : Poly Γ fun i => frameOf (x i).1 := brisk_prepare hn hx.fst h, fun i => sure_prepare (h i)
  have inner := brisk_embedVia (Γ := Γ.ext (fun i => RatVector (d i)) ⊤) hn.weaken hx.fst.weaken (fun _ => h _)
    frame.weaken lattice.weaken .var short.weaken
  exact brisk_subst (brisk_roundsOn hn hx.fst h frame lattice hx.snd 1 (.out inner.feas)) (fun _ _ _ => trivial) inner
    fun _ _ => trivial

theorem brisk_bddVia : Brisk Γ ans fun i => bddVia (x i) :=
  have inner :=
    brisk_unique (Γ := Γ.ext _ fun i (C : RatMatrix (d i + 1) (n i + 1)) => HasIndependentColumns C) short.weaken
      .var (·.2.2)
  brisk_subst (brisk_bddUnique (.out inner.feas) hx h) (fun i => (queries_bddUnique (h i)).asks) inner
    fun _ _ => trivial

omit short hx h

theorem brisk_usvpVia {B : ∀ i, RatMatrix (d i) (n i)}
    {ans : ∀ i, AllowedAnswers (askSig (RatMatrix (d i) (n i) × RatVector (d i)) fun _ => RatVector (d i))}
    (short : Short Γ (fun _ q => HasIndependentColumns q.1) ans) (hg : PolyU Γ g) (hB : Poly Γ B)
    (h : ∀ i, HasIndependentColumns (B i)) :
    Brisk Γ ans fun i => usvpVia (g i) (B i) := by
  have hn := PolyEnum.of_isBasis hB h
  have hp := polyU_nextPrime hg
  suffices rest : Brisk Γ ans fun i => (Alg.step [909, 12, 1] (nextPrime (g i))).bind fun p =>
      (Alg.step [909, 12, 1, 1] ((pairs (n i) p).map (coset (B i) p))).bind fun Q =>
        ((cands Q id uncoset).bind (.step [909, 12, 2])).bind fun l => .step [909, 12, 3] (shortest l) from
    .bind .tick rest.weaken
  keep prime : Poly Γ fun i => nextPrime (g i) := hp.toPoly
  have few : PolyU Γ fun i => nextPrime (g i) := .of_le prime hp fun _ => le_rfl
  keep queries : Poly Γ fun i => (pairs (n i) (nextPrime (g i))).map (coset (B i) (nextPrime (g i))) :=
    (pairs.poly few hn).list_map (coset.poly hn.weaken hB.weaken prime.weaken .var)
  refine ((short.cands (q := fun _ => id) (f := fun _ => uncoset) queries .var (fun i y mem => ?_)
    (poly_uncoset hn.weaken⁺ Poly.var.weaken.fst Poly.var.weaken.snd .var)).bind (.step _ .var)).bind
      (.step _ (poly_shortest .var))
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 mem
  exact isBasis_coset (h i) (nextPrime_spec _).1.ne_zero j

end QL.LM09
