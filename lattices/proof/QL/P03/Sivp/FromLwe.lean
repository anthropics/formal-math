/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P03.Levels.Theorem
public import QL.P03.Sivp.Transfer
import QL.P03.Transfer.Spans
import QL.P03.Invert.Methods
public import QL.P03.Levels.Coherent
import QL.P03.Peel.Peeling
import QL.Num.Logs.Basic

/-! # Paper 3, Theorem B and Proposition 16.5

Theorem 18.6 and Proposition 16.4 are applied to the algorithm of Theorem 16.3. -/

public section

namespace QL.P03

open QL.Common Real

/-! ## The constants -/

namespace LweArgs

variable (a : LweArgs) (n : ℕ)

/-- A rational number in `[g, 2 g]`. -/
@[expose] noncomputable def g : ℚ := (a.lv n).factor cLv

/-- A rational number in `[g', 2 g']`. -/
@[expose] noncomputable def g' : ℚ := (a.lv n).factor' cLv

end LweArgs

/-- The constant of Theorem B in `Q` and `γ`. -/
@[expose] def cB : ℕ := 10 ^ 4 * cSivp * cLv

theorem cLv_le_cB : cLv ≤ cB := by norm_num [cLv, cB, cSivp, cOne_eq]

/-- The exponent in the number of calls. -/
@[expose] def eB (i : ℕ) : ℕ := 20 * (cRuns i + eLv) + 1

variable {fl : LweArgs → ℕ → ℕ} {ξ : ℝ} {dom : LweArgs → ℕ → Prop} {A H : LweArgs → ℕ → ℝ}
  {T : Lv → ℕ → ℕ → ℕ → ∀ x : TransQ, Printed (Option (TransA x))} {a a' : LweArgs} {i n : ℕ}

/-! ## The numbers `g` and `g'` -/

private theorem app_add_mem {x : ℝ} [HasApp x] (hx : 2 / 3 ≤ x) :
    ((QL.app x 2 + 1 / 4 : ℚ) : ℝ) ∈ Set.Icc x (2 * x) := by
  obtain ⟨lower, upper⟩ := abs_le.1 (app_spec x 2)
  push_cast
  constructor <;> linarith

private theorem LweArgs.ell_eq (a : LweArgs) (n : ℕ) : a.ell n = log ((n * a.m / a.δ : ℚ) : ℝ) := by
  rw [ell]
  norm_cast

namespace LweArgs.Valid

variable (h : a.Valid)
include h

theorem α_mem : (a.α : ℝ) ∈ Set.Ioo 0 1 := by
  obtain ⟨-, -, -, α_pos, α_lt, -⟩ := h
  exact ⟨mod_cast α_pos, mod_cast α_lt⟩

private theorem le_mul : n ≤ n * a.m * ⌈1 / a.δ⌉₊ :=
  (Nat.le_mul_of_pos_right _ h.one_le_m).trans (Nat.le_mul_of_pos_right _ h.one_le_ceil)

/-- `n^c` runs with `count n e` calls each. -/
private theorem mul_count_le {c e Q : ℕ} (hQ : Q ≤ n ^ c) : Q * a.count n e ≤ a.count n (c + e) := by
  rw [count, count, pow_add]
  gcongr
  exact hQ.trans (Nat.pow_le_pow_left h.le_mul c)

variable (hn : 2 ≤ n)
include hn

theorem ell_pos : 0 < a.ell n := (log_pos one_lt_two).trans_le (h.log_two_le_ell hn)

private theorem le_sqrt_ell : 2 / 3 ≤ √(a.ell n) := by logs [h.log_two_le_ell hn, 1 / 2 ≤ a.ell n]

private theorem le_sqrt_mul_ell : 2 / 3 ≤ √(n * a.ell n) := by logs [h.log_two_le_ell hn, 1 / 2 ≤ a.ell n]

theorem g_mem : (a.g n : ℝ) ∈ Set.Icc (cLv * n * √(a.ell n) / a.α) (2 * (cLv * n * √(a.ell n) / a.α)) := by
  have α_pos : (0 : ℝ) < a.α := h.α_mem.1
  obtain ⟨lower, upper⟩ := app_add_mem (a.ell_eq n ▸ h.le_sqrt_ell hn)
  rw [g, Lv.factor, Rat.cast_div, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, ell_eq]
  constructor
  · gcongr
  · rw [← mul_div_assoc, mul_left_comm]
    gcongr

theorem g'_mem : (a.g' n : ℝ) ∈ Set.Icc (cLv * √(n * a.ell n)) (2 * (cLv * √(n * a.ell n))) := by
  obtain ⟨lower, upper⟩ := app_add_mem (a.ell_eq n ▸ h.le_sqrt_mul_ell hn)
  rw [g', Lv.factor', Rat.cast_mul, Rat.cast_natCast, ell_eq]
  constructor
  · gcongr
  · rw [mul_left_comm]
    gcongr

theorem one_le_g : 1 ≤ a.g n := by logs [h.α_mem, (h.g_mem hn).1, h.le_sqrt_ell hn, cLv]

theorem one_le_g' : 1 ≤ a.g' n := by logs [(h.g'_mem hn).1, h.le_sqrt_mul_ell hn, cLv]

end LweArgs.Valid

/-! ## The runs of the algorithm `ℛ` -/

section
variable {Γ : Ctx} {z : Γ.ι → LweAt} (hz : Poly Γ z)
include hz

private theorem poly_factor : Poly Γ fun j => (z j).a.g (z j).n := by
  poly [LweArgs.g, Lv.factor]

private theorem poly_factor' : Poly Γ fun j => (z j).a.g' (z j).n := by
  poly [LweArgs.g', Lv.factor']

end

private theorem sub_transferUpTo {g g' f f' : ℝ} (h : g ≤ f) (h' : g' ≤ f') (A H : EReal) (n : ℕ) :
    (TransferUpTo f f' A H n).Sub (TransferUpTo g g' A H n) := by
  refine Search.sub_all fun _ hk => ⟨hk, fun q hq => ⟨hq, ?_⟩⟩
  have level_pos : (0 : ℝ) < q.2 := mod_cast hq.2.1
  rintro (v | v)
  · exact fun ⟨full, short⟩ => ⟨full, fun i => (short i).trans (by gcongr)⟩
  · exact fun ⟨mem, ne, short⟩ => ⟨mem, ne, short.trans (by gcongr)⟩

section
variable [HMode] [Phase] [Among] {Γ : Ctx} {z : Γ.ι → LweAt} {x y : Γ.ι → ℕ} {ok : Γ.ι → TransQ → Prop}
  {R : Γ.ι → Plug → ∀ q : TransQ, Printed (Option (TransA q))} {Hyp : ∀ j, HBox (x j) (y j) → Prop}

variable (Γ z A H ok R Hyp) in
/-- On the inputs with `ok`, a box with `Hyp` yields an algorithm as in Definition 15.2 that follows `R`. -/
abbrev Runs : Prop :=
  HDoes (Γ.ext (fun _ => TransQ) ok) (x ·.1) (y ·.1) (fun _ => 1) (fun p => (z p.1).a.count (z p.1).n eLv)
    (fun p 𝓑 => R p.1 𝓑 p.2.1) (fun p γ μ => Hyp p.1 γ →
      ((z p.1).a.task (z p.1).n (A (z p.1).a (z p.1).n) (H (z p.1).a (z p.1).n)).IsInstance p.2.1 →
      1 / 2 ≤ ((z p.1).a.task (z p.1).n (A (z p.1).a (z p.1).n) (H (z p.1).a (z p.1).n)).wins p.2.1 μ) tolerance

omit [HMode] [Phase] in
variable (z A H Hyp) in
/-- On every input there is a law as for an algorithm as in Definition 15.2. -/
abbrev Spare : Prop := ∀ j γ, Among.ok γ.env → Hyp j γ → ∀ q, ∃ μ,
  ((z j).a.task (z j).n (A (z j).a (z j).n) (H (z j).a (z j).n)).IsInstance q →
    1 / 2 ≤ ((z j).a.task (z j).n (A (z j).a (z j).n) (H (z j).a (z j).n)).wins q μ

theorem LweTransfers.runs (hR : LweTransfers dom A H T) (hz : Poly Γ z) (hx : PolyU Γ x) (hy : PolyU Γ y)
    (range : ∀ j, LvRange dom (z j).a (z j).n) (upTo : ∀ j q, ok j q → q.UpTo (z j).n) :
    Runs A H Γ z ok (fun j _ => T ((z j).a.lv (z j).n) (z j).a.k (z j).a.p (z j).a.q)
      fun j (β : HBox (x j) (y j)) => (z j).a.Tells β :=
  hR.does (Γ := Γ.ext _ ok) (w := fun p => (⟨z p.1, range p.1⟩, ⟨x p.1⟩, ⟨y p.1⟩))
    (le_par hz.weaken hx.weaken hy.weaken) .var
    fun p => upTo _ _ p.2.2

theorem LweTransfers.exists_wins (hR : LweTransfers dom A H T) (range : LvRange dom a n) {x y} {β : HBox x y}
    (env : Among.ok β.env) (hβ : a.Tells β) (q) :
    ∃ μ, (a.task n (A a n) (H a n)).IsInstance q → 1 / 2 ≤ (a.task n (A a n) (H a n)).wins q μ := by
  by_cases hq : q.UpTo n
  · exact ((hR.runs (Γ := .of Unit) (z := fun _ => ⟨a, n⟩) (.const _) (.un_const x) (.un_const y) (fun _ => range)
      fun _ _ => id).exists_law ⟨(), q, hq⟩ β env).imp fun _ wins => wins hβ
  · exact ⟨.pure none, fun inst => (hq (TransQ.upTo_of_inst inst)).elim⟩

/-- The calls of `t` are answered by the algorithm `ℛ`, whose factors are at most `a.g n` and `a.g' n`. -/
private theorem Runs.via (h : Runs A H Γ z ok R Hyp) (spare : Spare A H z Hyp)
    (valid : ∀ j, (z j).a.Valid ∧ 2 ≤ (z j).n) (hg : Poly Γ fun j => ((z j).a.g (z j).n, (z j).a.g' (z j).n))
    {Q : Γ.ι → ℕ} {γ : Γ.ι → Type} [∀ j, Enc (γ j)] {t : ∀ j, Alg TransAsk (γ j)}
    (ht : Brisk Γ (fun j => askAns (transBd ((z j).a.g (z j).n) ((z j).a.g' (z j).n))) t)
    (asks : ∀ j, (t j).Asks (askAns (transBd ((z j).a.g (z j).n) ((z j).a.g' (z j).n))) (Sum.elim ⊤ (ok j)))
    (runs : ∀ j, (t j).wp ((Laws.on ⊤).fn queryPrice) 0 0 ≤ Q j) :
    HDoes Γ x y (fun _ => 1) (fun j => Q j * (z j).a.count (z j).n eLv)
      (fun j 𝓑 => .via (transBd ((z j).a.g (z j).n) ((z j).a.g' (z j).n)) (t j) (R j 𝓑))
      (fun j β μ =>
        Hyp j β → ∃ 𝒪 : RandomFunction TransQ TransA, 𝒪.Solves (TransferUpTo ((z j).a.g (z j).n) ((z j).a.g' (z j).n)
        (A (z j).a (z j).n) (H (z j).a (z j).n) (z j).n) (1 / 2) ∧
        (t j).Dist (askLaws (transBd ((z j).a.g (z j).n) ((z j).a.g' (z j).n)) 𝒪.spec) μ) tolerance := by
  refine (HDoes.via (L := fun j β q μ => Hyp j β →
      ((z j).a.task (z j).n (A (z j).a (z j).n) (H (z j).a (z j).n)).IsInstance q →
        1 / 2 ≤ ((z j).a.task (z j).n (A (z j).a (z j).n) (H (z j).a (z j).n)).wins q μ) h
    (.of_brisk ht (readable_transBd hg.fst hg.snd)) asks fun j => total_eq_queryPrice.trans_le
      ((Alg.wp_mono_laws (L' := .on ⊤) (fun _ _ _ _ _ => trivial) le_rfl le_rfl).trans (runs j))).imp'
    fun j β μ env _ law hβ => ?_
  obtain ⟨valid, two_le⟩ := valid j
  have sub := sub_transferUpTo (valid.g_mem two_le).1 (valid.g'_mem two_le).1 (A (z j).a (z j).n) (H (z j).a (z j).n)
    (z j).n
  exact (law fun q _ => (spare j β env hβ q).imp fun _ wins _ => wins).imp fun 𝒪 => .imp_left fun wins q hq =>
    (wins q hβ (sub q hq).1).trans (sub.wins_le hq _)

end

/-! ## Theorem 18.6 applied to the algorithm `ℛ` -/

/-- The hypotheses of Theorem 18.6 hold. -/
structure SivpRange (dom : LweArgs → ℕ → Prop) (A H : LweArgs → ℕ → ℝ) (fl : LweArgs → ℕ → ℕ) (ξ : ℝ) (a : LweArgs)
    (n : ℕ) : Prop where
  valid : a.Valid
  two_le : 2 ≤ n
  mem : dom a n
  floor : IsFloor (A a n) (some (fl a n))
  height : hSivp cSivp n (a.g n) ≤ H a n
  area : (n / ξ + cSlack * √n) * hSivp cSivp n (a.g n) ≤ A a n

private theorem SivpRange.sivpIn (h : SivpRange dom A H fl ξ a n) (hξ : 1 ≤ ξ ∧ ξ ≤ xi i) {B : RatMatrix n n}
    (hB : HasIndependentColumns B) : SivpIn i ξ ⟨n, a.g n, a.g' n, some (fl a n)⟩ (A a n) (H a n) B :=
  ⟨hξ, ⟨h.two_le, h.valid.one_le_g h.two_le, h.valid.one_le_g' h.two_le⟩, h.floor, EReal.coe_le_coe h.height,
    hB, one_le_two.trans h.two_le, le_rfl, EReal.coe_le_coe h.area⟩

variable (fl i) in
/-- The algorithm of Theorem 18.6 runs the algorithm `ℛ` on inputs of at most `s` bits. -/
abbrev LweAt.Short (z : LweAt) (s : ℕ) : Prop := ∀ B : RatMatrix z.n z.n, HasIndependentColumns B →
  (sivpText ⟨z.n, z.a.g z.n, z.a.g' z.n, some (fl z.a z.n)⟩ i z.n B).Asks (askAns (transBd (z.a.g z.n) (z.a.g' z.n)))
    (Sum.elim ⊤ (TransQ.Within z.n s))

/-- «On inputs `(B, t)` of size polynomial in `n`.» -/
theorem exists_short (hξ : 1 ≤ ξ ∧ ξ ≤ xi i) {δ : Type} [Enc δ] {z : δ → LweAt} (hz : Poly (.of δ) z)
    (range : ∀ j, SivpRange dom A H fl ξ (z j).a (z j).n) : ∃ s, PolyU (.of δ) s ∧ ∀ j, (z j).Short fl i (s j) := by
  obtain ⟨-, -, s, hs, small⟩ := sivpText_spec i
  obtain ⟨s', hs', le⟩ := (ok_of (δ := δ)).unary _
    ((PBd.const 2).mul (hs.le (Poly.le_given (φ := fun j : δ => (⟨(z j).n, (z j).a.g (z j).n, (z j).a.g' (z j).n,
      some (fl (z j).a (z j).n)⟩ : SivpPar)) (LweAt.polyU_n hz))))
  exact ⟨s', hs', fun j B hB => (small ((range j).sivpIn hξ hB)).mono (Sum.rec (fun _ _ => trivial) fun _ short =>
    ⟨((Nat.le_succ _).trans_eq (BinaryTree.length_prefixCode _)).trans ((Nat.mul_le_mul_left 2 short.1).trans (le j)),
      short.2⟩)⟩

theorem LweArgs.Valid.one_le_factor (h : a.Valid) (hn : 2 ≤ n) : (1 : ℝ) ≤ cSivp * √(n * a.g n * a.g' n) := by
  have one_le : 1 ≤ a.g n := h.one_le_g hn
  have one_le' : 1 ≤ a.g' n := h.one_le_g' hn
  have pos : 1 ≤ n := one_le_two.trans hn
  calc (1 : ℝ) = 1 * √(1 * 1 * 1) := by simp
    _ ≤ _ := by gcongr <;> first | assumption_mod_cast | norm_num [cSivp, cOne_eq]

section
variable [HMode] [Phase] [Among]

section
variable {Γ : Ctx} {z : Γ.ι → LweAt} {x y : Γ.ι → ℕ} {B : ∀ j, RatMatrix (z j).n (z j).n}
  {Hyp : ∀ j, HBox (x j) (y j) → Prop} (hz : Poly Γ z) (hB : Poly Γ B) (basis : ∀ j, HasIndependentColumns (B j))
include hz hB basis

/-- Theorem 18.6 applied to an algorithm as in Definition 15.2 for the inputs of at most `s` bits; `fl a n = ⌊A⌋`, and
`ξ ≤ ξ_i`. -/
theorem Runs.sivp (hξ : 1 ≤ ξ ∧ ξ ≤ xi i) (hfl : Poly (.of LweAt) fun z => fl z.a z.n)
    (range : ∀ j, SivpRange dom A H fl ξ (z j).a (z j).n) {s : Γ.ι → ℕ} (hs : PBd Γ s)
    (short : ∀ j, (z j).Short fl i (s j)) {R} (h : Runs A H Γ z (fun j => TransQ.Within (z j).n (s j)) R Hyp)
    (spare : Spare A H z Hyp) :
    HDoes Γ x y (fun _ => 1) (fun j => (z j).a.count (z j).n (cRuns i + eLv))
      (fun j 𝓑 => @sivpByLevels _ sivpMethods i ((z j).a.g (z j).n) ((z j).a.g' (z j).n) (fl (z j).a (z j).n) (R j 𝓑)
        (B j)) (fun j β μ => Hyp j β → 1 - 2⁻¹ ^ (z j).n ≤
          (SIVP (z j).n (cSivp * √((z j).n * (z j).a.g (z j).n * (z j).a.g' (z j).n))).wins (B j) μ) tolerance := by
  obtain ⟨spec, time, -⟩ := sivpText_spec i
  unfold sivpByLevels
  refine .stored _ ((poly_factor hz).mk ((poly_factor' hz).mk (hfl.le (.call hz)))) ?_
  let Δ := Γ.ext _ fun j v => v = ((z j).a.g (z j).n, (z j).a.g' (z j).n, fl (z j).a (z j).n)
  have stored : Poly Δ fun j => ((z j.1).a.g (z j.1).n, (z j.1).a.g' (z j.1).n, fl (z j.1).a (z j.1).n) :=
    Poly.var.congr (·.2.2)
  have hn := (LweAt.polyU_n hz).weaken (P := fun j v => v = ((z j).a.g (z j).n, (z j).a.g' (z j).n, fl (z j).a (z j).n))
  have input j := (range j).sivpIn hξ (basis j)
  have small : Small Δ (fun _ => TransQ) fun j => TransQ.Within (z j.1).n (s j.1) := .of_le hs.weaken fun _ q fits =>
    le_trans (by have := (enc q).length_prefixCode; unfold leafCount; omega) fits.1
  have served : Runs A H Δ (z ·.1) (fun j => TransQ.Within (z j.1).n (s j.1)) (R ·.1) fun j => Hyp j.1 :=
    h.le (Ctx.Le.refl.ext.ext.cut (Poly.var.resize_small small.weaken (·.2.2)) (·.2.2))
  have par : Poly Δ fun j => SivpPar.mk (z j.1).n ((z j.1).a.g (z j.1).n) ((z j.1).a.g' (z j.1).n)
      (some (fl (z j.1).a (z j.1).n)) :=
    SivpPar.poly_of hn stored.fst stored.snd.fst stored.snd.snd.some
  have brisk := time par hn hB.weaken fun j => ⟨_, _, _, input j.1⟩
  have runs := served.via (spare ·.1) (fun j => ⟨(range j.1).valid, (range j.1).two_le⟩) (stored.fst.mk stored.snd.fst)
    brisk (fun j => short j.1 _ (basis j.1)) fun j => (spec (input j.1)).2
  refine (runs.calls fun j => (range j.1).valid.mul_count_le le_rfl).imp fun j β μ law hβ => ?_
  obtain ⟨𝒪, solves, law⟩ := law hβ
  exact law.le_pr_of_prob ((spec (input j.1)).1 𝒪 solves)

/-- «In ranks below a constant, SIVP can be solved exactly in polynomial time.» -/
theorem does_exactBelow {c : Γ.ι → ℕ} {γ : Γ.ι → ℝ} (one_le : ∀ j, 1 ≤ γ j)
    {P : ∀ j, Plug → Printed (Option (Family (z j).n))}
    (h : HDoes (Γ.sub fun j => ¬(z j).n < nLv) (x ·.1) (y ·.1) (fun _ => 1) (c ·.1) (fun j => P j.1)
      (fun j β μ => Hyp j.1 β → 1 - 2⁻¹ ^ (z j.1).n ≤ (SIVP (z j.1).n (γ j.1)).wins (B j.1) μ) tolerance) :
    HDoes Γ x y (fun _ => 1) c (fun j 𝓑 => @exactBelow _ sivpMethods nLv (B j) (P j 𝓑))
      (fun j β μ => Hyp j β → 1 - 2⁻¹ ^ (z j).n ≤ (SIVP (z j).n (γ j)).wins (B j) μ) tolerance := by
  have hn := LweAt.polyU_n hz
  refine .cases (hn.toPoly.nat_lt (.const nLv)) ?small ?large
  case large => exact h.text fun j _ _ _ printed => by simpa only [exactBelow, j.2, ite_false] using printed
  let Δ := Γ.sub fun j => (z j).n < nLv
  have time : PBd Δ fun j => 2 ^ (z j.1).n := (PBd.const (2 ^ nLv)).of_le fun j => Nat.pow_le_pow_right two_pos j.2.le
  have exact := Mic08.poly_exactSMP hn.weakenSub hn.weakenSub time hB.weakenSub (basis ·.1)
  have solves (j : Δ.ι) := P02.sivp_mono (Mic08.exactSIVP_sol (basis j.1)) (one_le j.1)
  have alone := HDoes.alone (Γ := Δ) (a := (x ·.1)) (o := (y ·.1)) (N := fun _ => 1) (c := (c ·.1)) (s := tolerance)
    (R := fun j o => ∃ v ∈ o, (SIVP _ (γ j.1)).IsSolution (B j.1) v) (K := ⊤) (.step [18, 0, 1] exact.some)
    fun j => .step ⟨_, rfl, solves j⟩
  refine .text (alone.imp' (fun _ _ _ _ all _ _ => ?wins) fun _ _ _ => trivial) fun j _ _ _ printed => ?printed
  case wins => exact (sub_le_self _ (by positivity)).trans (PMF.pr_eq_one all).ge
  simp only [exactBelow, j.2, ite_true]
  exact printed

end

private theorem LweTransfers.findsFrom_sivp (hR : LweTransfers dom A H T) (hfl : Poly (.of LweAt) fun z => fl z.a z.n)
    (hξ : 1 ≤ ξ ∧ ξ ≤ xi i) : FindsFrom LweArgs.Tells (fun a n => SivpRange dom A H fl ξ a n ∧ nLv ≤ n)
      (fun a n => (SIVP n (cSivp * √(n * a.g n * a.g' n))).IsSolution) (cRuns i + eLv)
      fun a n => @sivpByLevels _ sivpMethods i (a.g n) (a.g' n) (fl a n) (T (a.lv n) a.k a.p a.q) := by
  let D := Dom fun a n => SivpRange dom A H fl ξ a n ∧ nLv ≤ n
  have range (z : D) : LvRange dom z.1.a z.1.n := ⟨z.2.1.valid, z.2.2, z.2.1.mem⟩
  have hw := red_par (I := fun z : D => RatMatrix z.1.n z.1.n) (P := fun _ => HasIndependentColumns)
  obtain ⟨s, hs, short⟩ := exists_short hξ (δ := D) Poly.self.val (·.2.1)
  exact .of_does (poly_at_count Poly.self.val _) ((Runs.sivp hw.param.val .var (·.2.2) hξ hfl (·.1.1.2.1)
    (PolyU.bd (hs.le (.call hw.param))) (short ·.1.1)
      (hR.runs hw.param.val hw.ins hw.outs (range ·.1.1) fun _ _ => And.right)
    fun j _ => hR.exists_wins (range j.1.1)).imp fun _ _ _ wins hβ _ => wins hβ)

/-- An algorithm for the ranks from `nLv` on gives an algorithm for all ranks. -/
private theorem FindsFrom.exists_exactBelow {Hyp : LweArgs → ∀ {x y}, HBox x y → Prop} {r : LweArgs → ℕ → Prop}
    {γ : LweArgs → ℕ → ℝ} {e P}
    (h : FindsFrom Hyp (fun a n => r a n ∧ nLv ≤ n) (fun a n => (SIVP n (γ a n)).IsSolution) e P)
    (one_le : ∀ a n, r a n → 1 ≤ γ a n) :
    FindsFrom Hyp r (fun a n => (SIVP n (γ a n)).IsSolution) e fun a n B =>
      @exactBelow _ sivpMethods nLv B (P a n B) := by
  let Γ := RedCtx fun (z : Dom r) (B : RatMatrix z.1.n z.1.n) => HasIndependentColumns B
  have hw : Γ.Le (ParCtx _) (·.1) := Ctx.Le.refl.ext
  have large := h.does (Γ := Γ.sub fun j => ¬j.1.1.1.n < nLv)
    (w := fun j => (⟨j.1.1.1.1, j.1.1.1.2, not_lt.1 j.2⟩, j.1.1.2)) (hw.sub.reparam hw.param.val.weakenSub)
    Poly.var.weakenSub (·.1.2.2)
  exact .of_does (poly_at_count Poly.self.val e) ((does_exactBelow (Γ := Γ) hw.param.val .var (·.2.2)
    (Hyp := fun j β => Hyp j.1.1.1.a β) (fun j => one_le _ _ j.1.1.2)
    (.imp large fun j _ _ wins hβ => wins hβ j.1.2.2)).imp fun _ _ _ wins hβ _ => wins hβ)

end

/-! ## Proposition 16.4 applied to the algorithm `ℛ` -/

/-- The hypotheses of Proposition 16.4 hold. -/
private structure MinimaRange (dom : LweArgs → ℕ → Prop) (A H : LweArgs → ℕ → ℝ) (a : LweArgs) (n : ℕ) : Prop
    extends LvRange dom a n where
  area : n * (logb 2 (a.g n) + 2) ≤ A a n
  height : logb 2 (a.g n) + 2 ≤ H a n

section
variable [HMode] [Phase] [Among] (hR : LweTransfers dom A H T)
include hR

private theorem LweTransfers.does_spans {Γ : Ctx} {z : Γ.ι → LweAt} {x y : Γ.ι → ℕ} {B : ∀ j, RatMatrix (z j).n (z j).n}
    (hz : Poly Γ z) (hx : PolyU Γ x) (hy : PolyU Γ y) (hB : Poly Γ B) (basis : ∀ j, HasIndependentColumns (B j))
    (range : ∀ j, MinimaRange dom A H (z j).a (z j).n) :
    HDoes Γ x y (fun _ => 1) (fun j => (z j).a.count (z j).n (7 + eLv))
      (fun j _ => ((z j).a.lv (z j).n).spans cLv (T ((z j).a.lv (z j).n) (z j).a.k (z j).a.p (z j).a.q) (B j))
      (fun j β μ => (z j).a.Tells β → 1 - 2⁻¹ ^ (z j).n ≤ μ.prob {o | ∃ v ∈ o,
        (MinimaFiltration (z j).n (32 * (z j).a.g (z j).n * (z j).a.g' (z j).n)).IsSolution (B j) v}) tolerance := by
  let Δ := Γ.ext _ fun j v => v = ((z j).a.g (z j).n, (z j).a.g' (z j).n)
  have hg : Poly Δ fun j => ((z j.1).a.g (z j.1).n, (z j.1).a.g' (z j.1).n) := Poly.var.congr (·.2.2)
  have two_le j := (range j).two_le
  have one_le j := (range j).valid.one_le_g (two_le j)
  have one_le' j := (range j).valid.one_le_g' (two_le j)
  have served := hR.runs (Γ := Δ) hz.weaken hx.weaken hy.weaken (fun j => (range j.1).toLvRange) fun _ _ => id
  have time := brisk_spansByTrans (Γ := Δ) (bd := fun j => transBd ((z j.1).a.g (z j.1).n) ((z j.1).a.g' (z j.1).n))
    (LweAt.polyU_n hz).weaken hg.fst hg.snd hB.weaken (readable_transBd hg.fst hg.snd).bound.bd
    fun j => ⟨two_le j.1, one_le j.1, one_le' j.1, basis j.1⟩
  have runs := served.via (fun j _ => hR.exists_wins (range j.1).toLvRange)
    (fun j => ⟨(range j.1).valid, two_le j.1⟩) hg time
    (fun j q asked => spansByTrans_asks (two_le j.1) (one_le j.1) (one_le' j.1) (basis j.1) q
      (asked.mono fun _ _ _ => trivial)) fun j => spansByTrans_count (two_le j.1) (one_le j.1) (one_le' j.1) (basis j.1)
  refine .text (HDoes.stored [16, 5, 1] ((poly_factor hz).mk (poly_factor' hz))
    (Q := fun j _ g => .via (transBd g.1 g.2) (spansByTrans g.1 g.2 (B j))
      (T ((z j).a.lv (z j).n) (z j).a.k (z j).a.p (z j).a.q)) ?_)
    fun _ _ _ _ printed => by unfold LweArgs.g LweArgs.g' at printed; exact printed
  refine .imp (.calls runs fun j => ?_) (fun j β μ law hβ => ?_) fun _ _ _ => trivial
  · refine (range j.1).valid.mul_count_le (n := (z j.1).n) (c := 7) (e := eLv) ?_
    have large : 100 ≤ (z j.1).n := le_trans (by norm_num [nLv]) (range j.1).large
    calc _ = (z j.1).n ^ 5 * (9 * (7 * (z j.1).n + 4)) := by ring
      _ ≤ (z j.1).n ^ 5 * (z j.1).n ^ 2 := by gcongr; nlinarith
      _ = (z j.1).n ^ 7 := by ring
  · obtain ⟨𝒪, solves, law⟩ := law hβ
    exact law.le_pr_of_prob (spansByTrans_prob (two_le j.1) (one_le j.1) (one_le' j.1) (solves_clip solves)
      (EReal.coe_le_coe (range j.1).area) (EReal.coe_le_coe (range j.1).height) (basis j.1))

private theorem LweTransfers.findsFrom_minima :
    FindsFrom LweArgs.Tells (MinimaRange dom A H) (fun a n => (MinimaFiltration n (32 * a.g n * a.g' n)).IsSolution)
      (7 + eLv) fun a n => (a.lv n).spans cLv (T (a.lv n) a.k a.p a.q) :=
  have hw := red_par (I := fun z : Dom (MinimaRange dom A H) => RatMatrix z.1.n z.1.n)
    (P := fun _ => HasIndependentColumns)
  .of_does (poly_at_count Poly.self.val _) ((hR.does_spans hw.param.val hw.ins hw.outs .var (·.2.2) (·.1.1.2)).imp
    fun _ _ _ wins hβ _ => wins hβ)

end

/-! ## The numbers in the proof of Theorem B -/

/-- `a'` is `a`, or the parameters of the distinguisher of Lemma 3.3. -/
structure Akin (a a' : LweArgs) (n : ℕ) : Prop where
  valid : a.Valid
  valid' : a'.Valid
  two : 2 ≤ n
  k : a'.k = a.k
  q : a'.q = a.q
  α : a'.α = a.α
  ell : a'.ell n ≤ 20 * a.ell n

theorem LweArgs.Valid.akin_self (h : a.Valid) (hn : 2 ≤ n) : Akin a a n :=
  ⟨h, h, hn, rfl, rfl, rfl, by linarith [h.ell_pos hn]⟩

theorem LweArgs.Valid.akin_tester (h : a.Valid) (hn : 2 ≤ n) : Akin a a.tester n :=
  ⟨h, h.tester, hn, rfl, rfl, rfl, (h.ell_tester hn).2⟩

namespace Akin

variable (h : Akin a a' n)
include h

@[sign] theorem α_pos : (0 : ℝ) < a.α := h.valid.α_mem.1

@[sign] private theorem ell_pos : 0 < a.ell n := h.valid.ell_pos h.two

@[sign] private theorem one_le_g : 1 ≤ a'.g n := h.valid'.one_le_g h.two

@[sign] private theorem one_le_g' : 1 ≤ a'.g' n := h.valid'.one_le_g' h.two

private theorem g_le : (a'.g n : ℝ) ≤ 9 * cLv * n * √(a.ell n) / a.α := by
  have upper := (h.valid'.g_mem h.two).2
  rw [h.α] at upper
  logs [upper, h.ell, h.valid'.ell_pos h.two]

private theorem g'_le : (a'.g' n : ℝ) ≤ 9 * cLv * √n * √(a.ell n) := by
  logs [(h.valid'.g'_mem h.two).2, h.ell, h.valid'.ell_pos h.two]

private theorem g_mul_le : (a'.g n * a'.g' n : ℝ) ≤ (9 * cLv) ^ 2 * n ^ (3 / 2 : ℝ) * a.ell n / a.α := by
  logs [h.g_le, h.g'_le]

/-- «Within `C √(n g g') = C n^(5/4) √ℓ_δ α^(-1/2)`.» -/
theorem factor_le : cSivp * √(n * a'.g n * a'.g' n) ≤ a.factor cB n := by
  logs [h.g_mul_le, LweArgs.factor, cB]

private theorem one_le_hSivp : 1 ≤ hSivp cSivp n (a'.g n) := by
  logs [h.two, hSivp, cSivp, cOne, 1 / 2 ≤ log n]

/-- «The number `H₀` of Theorem 18.6 is at most `lg (Q/α) - 2`.» -/
private theorem hSivp_le : hSivp cSivp n (a'.g n) + 2 ≤ logb 2 (a.bigQ cB n / a.α) := by
  logs [h.two, h.g_le, hSivp, LweArgs.bigQ, cB, cSivp, cOne, 0 < log n]

theorem bigQ_pos : 0 < a.bigQ cB n / a.α :=
  div_pos (one_pos.trans_le (h.valid.one_le_bigQ h.two (by norm_num [cB, cSivp, cOne_eq, cLv]))) h.α_pos

/-- The last step of the proof of Theorem B, for a real number `l` in the place of `ℓ_q`. -/
private theorem range {l : ℝ} (hξ : 1 ≤ ξ ∧ ξ ≤ 2) (hl : logb 2 (a.bigQ cB n / a.α) ≤ l)
    (hn : n ≤ ξ * (a.k * l / logb 2 (a.bigQ cB n / a.α) - cSlack * √n)) :
    n < a.k * l ∧ hSivp cSivp n (a'.g n) ≤ l ∧ (n / ξ + cSlack * √n) * hSivp cSivp n (a'.g n) ≤ a.k * l - n := by
  have one_le := h.one_le_hSivp
  have height_le := h.hSivp_le
  generalize hSivp cSivp n (a'.g n) = H₀ at *
  generalize logb 2 (a.bigQ cB n / a.α) = L at *
  have n_pos : (0 : ℝ) < n := mod_cast two_pos.trans_le h.two
  have ξ_pos : 0 < ξ := one_pos.trans_le hξ.1
  generalize (a.k * l : ℝ) = x at *
  have L_pos : 0 < L := by linarith
  have rank_le : n / ξ + cSlack * √n ≤ x / L := by
    rw [← div_le_iff₀' ξ_pos] at hn
    linarith
  have half_le : (n : ℝ) / 2 ≤ x / L := le_trans (by logs [n / 2 ≤ n / ξ]) rank_le
  have x_pos : 0 < x := (div_pos_iff_of_pos_right L_pos).1 (by linarith)
  have twice : n ≤ 2 * x / (H₀ + 2) :=
    calc (n : ℝ) ≤ 2 * x / L := by rw [mul_div_assoc]; linarith
      _ ≤ 2 * x / (H₀ + 2) := by gcongr
  have lt : n < x := twice.trans_lt (by rw [div_lt_iff₀ (by linarith)]; nlinarith)
  have area : x * (1 - 2 / (H₀ + 2)) ≤ x - n := by
    rw [mul_sub, mul_one, mul_div_assoc', mul_comm x]
    linarith
  have ratio : x / L ≤ (x - n) / H₀ :=
    calc x / L ≤ x / (H₀ + 2) := by gcongr
      _ = x * (1 - 2 / (H₀ + 2)) / H₀ := by field
      _ ≤ (x - n) / H₀ := by gcongr
  exact ⟨lt, by linarith, (le_div_iff₀ (by linarith)).1 (rank_le.trans ratio)⟩

end Akin

section
variable [HMode] [Phase] [Among] [Alphabet] [Alphabet.Built]

/-- From distinguishers in large ranks to all ranks and, by Lemma 3.3, to solvers. -/
theorem FindsFrom.exists_allRanks {r : LweArgs → ℕ → Prop} {e P}
    (h : FindsFrom LweArgs.Tells (fun a n => SivpRange dom A H fl ξ a n ∧ nLv ≤ n)
      (fun a n => (SIVP n (cSivp * √(n * a.g n * a.g' n))).IsSolution) e P)
    (hξ : 1 ≤ ξ ∧ ξ ≤ xi i) (valid : ∀ a n, r a n → a.Valid ∧ 2 ≤ n)
    (range : ∀ {a a' n}, Akin a a' n → 1 ≤ ξ ∧ ξ ≤ 2 → r a n → SivpRange dom A H fl ξ a' n) :
    FindsFrom LweArgs.By r (fun a n => (SIVP n (a.factor cB n)).IsSolution) (20 * e + 1)
      fun a n B => @exactBelow _ sivpMethods nLv B (a.byTester (P · n B)) := by
  have serves {a a' n} (h : Akin a a' n) (hr : r a n ∧ nLv ≤ n) : (SivpRange dom A H fl ξ a' n ∧ nLv ≤ n) ∧
      (SIVP n (cSivp * √(n * a'.g n * a'.g' n))).IsSolution ≤ (SIVP n (a.factor cB n)).IsSolution :=
    ⟨⟨range h ⟨hξ.1, hξ.2.trans (xi_spec.1 i).2.le⟩ hr.1, hr.2⟩, fun _ _ => (P02.sivp_mono · h.factor_le)⟩
  choose args two_le using valid
  have large := h.exists_by (fun a n hr => ⟨args a n hr.1, two_le a n hr.1⟩)
    (fun a n hr => serves ((args a n hr.1).akin_self (two_le a n hr.1)) hr)
    fun a n hr => serves ((args a n hr.1).akin_tester (two_le a n hr.1)) hr
  exact large.exists_exactBelow fun a n hr =>
    ((args a n hr).one_le_factor (two_le a n hr)).trans ((args a n hr).akin_self (two_le a n hr)).factor_le

/-- Theorem 18.6 applied to the algorithm `ℛ`, for a distinguisher or a solver. -/
private theorem LweTransfers.exists_sivp {r : LweArgs → ℕ → Prop} (hR : LweTransfers dom A H T)
    (hfl : Poly (.of LweAt) fun z => fl z.a z.n) (hξ : 1 ≤ ξ ∧ ξ ≤ xi i) (valid : ∀ a n, r a n → a.Valid ∧ 2 ≤ n)
    (range : ∀ {a a' n}, Akin a a' n → 1 ≤ ξ ∧ ξ ≤ 2 → r a n → SivpRange dom A H fl ξ a' n) :
    FindsFrom LweArgs.By r (fun a n => (SIVP n (a.factor cB n)).IsSolution) (eB i)
      fun a n => @sivpFromLwe _ sivpMethods _ _ _ nLv cLv i T (fl · n) a :=
  (hR.findsFrom_sivp hfl hξ).exists_allRanks hξ valid range

end

/-! ## Theorem B -/

/-- `⌊A⌋` for `A = k ℓ_q - n`. -/
@[expose] def floorPow (a : LweArgs) (n : ℕ) : ℕ := a.k * Nat.log 2 a.q - n

theorem poly_floorPow : Poly (.of LweAt) fun z => floorPow z.a z.n := by
  have hz := Poly.self (δ := LweAt)
  poly [floorPow, poly_at_k hz]

theorem Akin.sivpRange (h : Akin a a' n) (hξ : 1 ≤ ξ ∧ ξ ≤ 2) (hr : a.InRange ξ cB n) :
    SivpRange LweArgs.Pow (fun a n => a.k * a.lq - n) (fun a _ => a.lq) floorPow ξ a' n := by
  obtain ⟨-, -, l, hq, hQ, hn⟩ := hr
  have log_q : Nat.log 2 a'.q = l := by rw [h.q, hq, Nat.log_pow one_lt_two]
  have log_le : logb 2 (a.bigQ cB n / a.α) ≤ l := by logs [h.bigQ_pos, a.bigQ cB n / a.α ≤ a.q]
  obtain ⟨lt, height, area⟩ := h.range hξ log_le hn
  replace lt : n < a.k * l := mod_cast lt
  refine ⟨h.valid', h.two, ?_, ?_, ?_, ?_⟩ <;> simp only [LweArgs.Pow, LweArgs.lq, log_q, h.k]
  · exact ⟨h.q.trans hq, lt⟩
  · simp [IsFloor, floorPow, log_q, h.k, Nat.cast_sub lt.le, EReal.coe_lt_coe_iff, -EReal.coe_sub, -EReal.coe_add]
  · exact height
  · exact area

/-- The algorithm of Theorem B, with its methods and constants. -/
abbrev thmBText [Circuits] : ℕ → LweArgs → ∀ n, RatMatrix n n → Printed (Option (Fin n → RatVector n)) :=
  @thmB sivpMethods _ _ nLv cLv

/-- P03 Theorem B, with a bound for the number of calls. -/
theorem exists_thmB [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow]
    (hξ : 1 ≤ ξ ∧ ξ ≤ xi i) :
    FindsFrom LweArgs.By (·.InRange ξ cB) (fun a n => (SIVP n (a.factor cB n)).IsSolution) (eB i) (thmBText i) :=
  levels_pow.exists_sivp poly_floorPow hξ (fun _ _ ⟨valid, two_le, _⟩ => ⟨valid, two_le⟩) Akin.sivpRange

/-! ## Arbitrary moduli -/

/-- `⌊A⌋` for `A = k lg (q/n)`. -/
private def floorMod (a : LweArgs) (n : ℕ) : ℕ := Nat.log 2 (a.q ^ a.k / n ^ a.k)

private theorem poly_floorMod : Poly (.of LweAt) fun z => floorMod z.a z.n := by poly [poly_at_k, floorMod]

private theorem isFloor_floorMod {k q : ℕ} (hn : 0 < n) (lt : n < q) :
    IsFloor (k * logb 2 (q / n) : ℝ) (some (Nat.log 2 (q ^ k / n ^ k))) := by
  have one_le : (1 : ℝ) ≤ (q / n) ^ k := one_le_pow₀ ((one_le_div (mod_cast hn)).2 (mod_cast lt.le))
  have floor : ⌊((q / n) ^ k : ℝ)⌋₊ = q ^ k / n ^ k := by
    rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow, Nat.floor_div_eq_div]
  have floor_lg : ⌊logb 2 ((q / n) ^ k)⌋ = Nat.log 2 (q ^ k / n ^ k) := by
    rw [← floor, ← Int.log_of_one_le_right 2 one_le, ← floor_logb_natCast (zero_le_one.trans one_le), Nat.cast_ofNat]
  simp only [IsFloor, EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff, ← logb_pow]
  exact_mod_cast Int.floor_eq_iff.1 floor_lg

theorem Akin.logb_bigQ_le (h : Akin a a' n) (hQ : n * a.bigQ cB n ≤ a.α * a.q) :
    logb 2 (a.bigQ cB n / a.α) ≤ logb 2 (a.q / n) := by
  logs [h.bigQ_pos, h.two, a.bigQ cB n / a.α ≤ a.q / n]

private theorem Akin.sivpRange_moduli (h : Akin a a' n) (hξ : 1 ≤ ξ ∧ ξ ≤ 2) (hr : a.InRange' ξ cB n) :
    SivpRange (fun a n => n < a.q) (fun a n => a.k * logb 2 (a.q / n)) (fun a n => logb 2 (a.q / n)) floorMod ξ
      a' n := by
  obtain ⟨-, -, hQ, hn⟩ := hr
  have pos : 0 < n := two_pos.trans_le h.two
  obtain ⟨-, height, area⟩ := h.range hξ (h.logb_bigQ_le hQ) hn
  have lt : n < a'.q := by
    by_contra! le
    have log_nonpos : logb 2 (a.q / n) ≤ 0 :=
      logb_nonpos one_lt_two (by positivity) (div_le_one_of_le₀ (mod_cast h.q ▸ le) n.cast_nonneg)
    linarith [h.one_le_hSivp]
  refine ⟨h.valid', h.two, lt, isFloor_floorMod pos lt, ?_, ?_⟩ <;> simp only [h.k, h.q]
  · exact height
  · linarith [n.cast_nonneg (α := ℝ)]

/-- Remark 18.7, the statement on Theorem B. -/
theorem exists_thmB' [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow]
    (hξ : 1 ≤ ξ ∧ ξ ≤ xi i) :
    FindsFrom LweArgs.By (·.InRange' ξ cB) (fun a n => (SIVP n (a.factor cB n)).IsSolution) (eB i)
      (@thmB' sivpMethods _ _ nLv cLv i) :=
  levels_moduli.exists_sivp poly_floorMod hξ (fun _ _ ⟨valid, two_le, _⟩ => ⟨valid, two_le⟩) Akin.sivpRange_moduli

/-! ## The filtration by minima -/

/-- The constant of Proposition 16.5. -/
@[expose] def cMin : ℕ := 10 ^ 5 * cLv ^ 2

/-- The exponent in the number of calls. -/
@[expose] def eMin : ℕ := 20 * (7 + eLv) + 1

/-- The hypotheses of Proposition 16.5. -/
@[expose] def InMinima (a : LweArgs) (n : ℕ) : Prop :=
  a.Valid ∧ nLv ≤ n ∧ ∃ l : ℕ, a.q = 2 ^ l ∧ cMin * n * √(a.ell n) ≤ a.α * a.q ∧
    n * logb 2 (cMin * n * √(a.ell n) / a.α) ≤ a.k * l

/-- «The hypotheses give `h + 2 ≤ ℓ_q` and `n (h + 2) ≤ k ℓ_q - n`.» -/
private theorem Akin.minimaRange (h : Akin a a' n) (hr : InMinima a n) :
    MinimaRange LweArgs.Pow (fun a n => a.k * a.lq - n) (fun a _ => a.lq) a' n := by
  obtain ⟨-, hn, l, hq, hQ, hk⟩ := hr
  have log_q : Nat.log 2 a'.q = l := by rw [h.q, hq, Nat.log_pow one_lt_two]
  have log_g_le : logb 2 (a'.g n) + 3 ≤ logb 2 (cMin * n * √(a.ell n) / a.α) := by logs [h.two, h.g_le, cMin, cLv]
  have log_le : logb 2 (cMin * n * √(a.ell n) / a.α) ≤ l := by logs [h.two, hq ▸ hQ, cMin, cLv]
  have area : n * (logb 2 (a'.g n) + 3) ≤ a.k * l := le_trans (by gcongr) hk
  have log_nonneg : 0 ≤ n * logb 2 (a'.g n) := by logs
  have n_pos : (0 : ℝ) < n := mod_cast two_pos.trans_le h.two
  have lt : (n : ℝ) < a.k * l := by linarith
  have height_le : logb 2 (a'.g n) + 2 ≤ l := by linarith
  have area_le : n * (logb 2 (a'.g n) + 2) ≤ a.k * l - n := by linarith
  refine ⟨⟨h.valid', hn, ?_⟩, ?_, ?_⟩ <;> simp only [LweArgs.Pow, LweArgs.lq, log_q, h.k]
  exacts [⟨h.q.trans hq, mod_cast lt⟩, area_le, height_le]

private theorem Akin.minima_sol_le (h : Akin a a' n) : (MinimaFiltration n (32 * a'.g n * a'.g' n)).IsSolution ≤
    (MinimaFiltration n (cMin * n ^ (3 / 2 : ℝ) * a.ell n / a.α)).IsSolution := by
  have factor_le : (32 * a'.g n * a'.g' n : ℝ) ≤ cMin * n ^ (3 / 2 : ℝ) * a.ell n / a.α := by
    logs [h.g_mul_le, cMin]
  exact fun B v sol => P02.minima_mono sol factor_le

/-- P03 Proposition 16.5. -/
theorem exists_minima [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow] :
    FindsFrom LweArgs.By InMinima
    (fun a n => (MinimaFiltration n (cMin * n ^ (3 / 2 : ℝ) * a.ell n / a.α)).IsSolution) eMin fun a =>
      a.minima cLv := by
  have valid (a n) (hr : InMinima a n) : a.Valid ∧ 2 ≤ n := ⟨hr.1, le_trans (by norm_num [nLv]) hr.2.1⟩
  refine levels_pow.findsFrom_minima.exists_by valid (fun a n hr => ?_) fun a n hr => ?_
  all_goals obtain ⟨ha, hn⟩ := valid a n hr
  · exact ⟨(ha.akin_self hn).minimaRange hr, (ha.akin_self hn).minima_sol_le⟩
  · exact ⟨(ha.akin_tester hn).minimaRange hr, (ha.akin_tester hn).minima_sol_le⟩

end QL.P03
