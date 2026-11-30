/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Untold
import QL.Cited.BLPRS13.Prog
public import QL.Text.Alg.Loops.Intervals
public import QL.Text.Alg.Course.Plain
import QL.Run.Texts.Draw
public import QL.Close.Words.Shapes
public import QL.Cited.BLPRS13.Switch
public import QL.Cited.BLPRS13.Main
public import QL.Cited.BLPRS13.Cells

/-! # BLPRS13, Corollary 3.2 and Theorem 4.1 on the trusted machine -/

public section

namespace QL.BLPRS

open MeasureTheory Common Real

/-! ## A reduction that chooses a program -/

section
variable {m n q n' q' : ℕ} {T : (Fin m → Pair n' q') → ℝ}

/-- The random map on samples that a program carries out. -/
@[expose] noncomputable def runOn (P : RProg) (x : Fin m → Pair n q) : Measure (Fin m → Pair n' q') :=
  (P.run (put x)).map get

theorem isRandom_runOn [NeZero q] (P : RProg) : IsRandom (runOn (m := m) (n := n) (q := q) (n' := n') (q' := q') P) :=
  ⟨(Measure.measurable_map _ measurable_get).comp (P.measurable_run.comp measurable_put), fun _ => by
    unfold runOn
    infer_instance⟩

theorem runOn_eq_of_impl [NeZero q] {P : RProg}
    {K : (Fin m → Pair n q) → Measure (Fin m → Pair n' q')} (h : Impl P get get K) : runOn P = K :=
  funext (run_put_of_impl h)

theorem pull_eq_ex (μ : PMF (Option RProg)) (hT : IsAcceptanceFunction T) (x : Fin m → Pair n q) :
    pull μ T x = μ.expectation fun o => o.elim 0 fun P => after (runOn P) T x := by
  simp only [after, runOn, integral_map measurable_get.aemeasurable hT.measurable.aestronglyMeasurable]
  rw [PMF.expectation, ← (Option.some_injective _).tsum_eq]
  · rfl
  · rintro (_ | P) hP
    · simp at hP
    · exact ⟨P, rfl⟩

theorem isAccept_run [NeZero q] (hT : IsAcceptanceFunction T) (o : Option RProg) :
    IsAcceptanceFunction fun x : Fin m → Pair n q => o.elim 0 fun P => after (runOn P) T x := by
  cases o
  exacts [IsAcceptanceFunction.zero, hT.after (isRandom_runOn _)]

end

/-! ## Corollary 3.2 -/

theorem pull_switchProg {m n q q' : ℕ} [NeZero q] [NeZero q'] {ρ : ℚ} (hρ : 0 < ρ) (B₂ : ℚ)
    {T : (Fin m → Pair n q') → ℝ} (hT : IsAcceptanceFunction T) :
    pull (q := q) (.pure (some (switchProg m n q q' ρ B₂))) T = after (switchAll q' √ρ √B₂) T := by
  funext x
  rw [pull_eq_ex _ hT, PMF.ex_pure, Option.elim_some, runOn_eq_of_impl (impl_switchProg q' hρ B₂)]

/-- An algorithm that writes down `switchProg` is a reduction as in Corollary 3.2. -/
private theorem modulusSwitching_of_maps {P : PolyOracleProgram} (untold : P.Untold)
    (maps : ∀ m n q q' ρ B₂, P.Maps (m + n) (m, n, q, q', ρ, B₂) (switchProg m n q q' ρ B₂)) : ModulusSwitching P := by
  refine ⟨untold, fun m n q q' _ _ ρ B₂ hn hq hB => ⟨maps m n q q' ρ B₂, wide_switchProg le_rfl, ?_⟩⟩
  intro D δ α β ε ζ T bounded _ hβ hε hε' smooth le hT wins
  have width : (q' : ℝ)⁻¹ * (√2 * etaBound n ε) ≤ √ρ :=
    le_sqrt_of_sq_le (by rwa [least_sq _ hε hn, inv_pow, ← div_eq_mul_inv])
  have ρ_pos : (0 : ℝ) < ρ := sqrt_pos.1 (width.trans_lt' (by positivity))
  have B_nonneg : (0 : ℝ) ≤ B₂ := mod_cast hB
  rw [pull_switchProg (mod_cast ρ_pos) B₂ hT]
  refine ⟨hT.after (isRandom_switchAll ..),
    wins_switchAll hε hε' hn hq (sqrt_nonneg _) hβ ?_ width ?_ hT wins⟩
  · simpa only [sq_sqrt B_nonneg, ← Rat.cast_intCast (α := ℝ), Rat.cast_lt] using bounded
  · rwa [mul_pow, sq_sqrt ρ_pos.le, sq_sqrt B_nonneg, ← mul_assoc]

/-- BLPRS13 Corollary 3.2. -/
theorem exists_modulusSwitching : ∃ᵈ s : MadeAfter, ModulusSwitching s.oalg := by
  let Γ := told (ι := ℕ × ℕ × ℕ × ℕ × ℚ × ℚ) (fun p => p.1 + p.2.1) id
  have given : Poly Γ fun p => (UnaryNumber.mk (p.1 + p.2.1), p) := .given
  have hm : PolyU Γ fun p => p.1 := .of_le (by poly) given.fst fun _ => Nat.le_add_right ..
  have hn : PolyU Γ fun p => p.2.1 := .of_le (by poly) given.fst fun _ => Nat.le_add_left ..
  have written : Poly Γ fun p => switchProg p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    unfold Γ at *
    poly
  obtain ⟨s, maps⟩ := written.exists_returns
  have input := Poly.given (x := id (α := ℕ × ℕ × ℕ × ℕ × ℚ × ℚ))
  obtain ⟨g, finds⟩ := exists_ticker_given (input.fst.nat_add input.snd.fst)
  exact ⟨(g, s), modulusSwitching_of_maps rfl fun m n q q' ρ B₂ => (maps (m, n, q, q', ρ, B₂)).after (finds _)⟩

/-- A rational number `ρ ≥ L` with `2 ρ N ≤ gap`, if `2 L N ≤ gap` and the inequality is strict or `gap` is rational. -/
private theorem exists_rat_between {L gap : ℝ} {N : ℕ} (le : 2 * L * N ≤ gap)
    (room : 2 * L * N < gap ∨ ∃ t : ℚ, gap = t) : ∃ ρ : ℚ, L ≤ ρ ∧ 2 * ρ * N ≤ gap := by
  obtain rfl | N_pos := N.eq_zero_or_pos
  · exact ⟨⌈L⌉, mod_cast Int.le_ceil L, by simpa using le⟩
  have scale (x : ℝ) : x ≤ gap / (2 * N) ↔ 2 * x * N ≤ gap := by
    rw [le_div_iff₀ (by positivity), mul_comm x, mul_right_comm]
  obtain strict | ⟨t, rfl⟩ := room
  · obtain ⟨ρ, lower, upper⟩ := exists_rat_btwn ((lt_div_iff₀ (by positivity)).2 (by linarith) : L < gap / (2 * N))
    exact ⟨ρ, lower.le, (scale _).1 upper.le⟩
  · exact ⟨t / (2 * N), by simpa using (scale L).2 le, (scale _).1 (by simp)⟩

/-- PAPER. [BLPRS13] Corollary 3.2 with the printed hypothesis, as P04 proof of Corollary 8.3 applies it, for a program
as in `ModulusSwitching` (one is named in `QL/Named/CitedLwe`). The program is given `⌊B²⌋` and a rational number
`ρ = r²` as in Lemma 3.5, which exists if the printed inequality is strict or `β² - α²` is rational; its length, a part
of the input, depends on the room in the inequality. -/
theorem ModulusSwitching.printed {P : PolyOracleProgram} (h : ModulusSwitching P) (m n q q' : ℕ) [NeZero q] [NeZero q']
    (α β B ε : ℝ) (hn : 1 ≤ n) (hq : q' ≤ q) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (le : α ^ 2 + 4 / π * log (2 * n * (1 + 1 / ε)) * (B / q') ^ 2 ≤ β ^ 2)
    (room : α ^ 2 + 4 / π * log (2 * n * (1 + 1 / ε)) * (B / q') ^ 2 < β ^ 2 ∨ ∃ t : ℚ, β ^ 2 - α ^ 2 = t) :
    ∃ ρ : ℚ, 2 / π * log (2 * n * (1 + 1 / ε)) / q' ^ 2 ≤ ρ ∧ α ^ 2 + 2 * ρ * ⌊B ^ 2⌋₊ ≤ β ^ 2 ∧
      let R := switchProg m n q q' ρ ⌊B ^ 2⌋₊
      P.Maps (m + n) (m, n, q, q', ρ, (⌊B ^ 2⌋₊ : ℚ)) R ∧ R.Above (q' ^ 2 * ρ) ∧
      ∀ (D : PMF (Fin n → ℤ)) (δ ζ : ℝ) (T : (Fin m → Pair n q') → ℝ), D.prob {s | B ^ 2 < (s ⬝ᵥ s : ℤ)} ≤ δ →
        IsAcceptanceFunction T → Wins T D β ζ → IsAcceptanceFunction (pull (n := n) (q := q) (.pure (some R)) T) ∧
          Wins (q := q) (pull (.pure (some R)) T) D α (ζ - (δ + 14 * ε * m)) := by
  let L := 2 / π * log (2 * n * (1 + 1 / ε)) / q' ^ 2
  have log_pos : 0 < log (2 * n * (1 + 1 / ε)) := (div_pos_iff_of_pos_right pi_pos).1 (sqrt_pos.1 (etaBound_pos hε hn))
  have floor_le : 2 * L * ⌊B ^ 2⌋₊ ≤ 4 / π * log (2 * n * (1 + 1 / ε)) * (B / q') ^ 2 :=
    calc 2 * L * ⌊B ^ 2⌋₊ ≤ 2 * L * B ^ 2 := by gcongr; exact Nat.floor_le (sq_nonneg B)
      _ = _ := by ring
  obtain ⟨ρ, smooth, rate⟩ := exists_rat_between (L := L) (gap := β ^ 2 - α ^ 2) (N := ⌊B ^ 2⌋₊) (by linarith)
    (room.imp_left fun strict => by linarith)
  obtain ⟨maps, wide, reduces⟩ := h.2 m n q q' ρ ⌊B ^ 2⌋₊ hn hq (by positivity)
  refine ⟨ρ, smooth, by linarith, maps, wide, fun D δ ζ T hD => reduces D δ α β ε ζ T
    (le_trans (PMF.pr_mono _ fun s long => ?_) hD) hα hβ hε hε' smooth (by push_cast; linarith)⟩
  have integer : (⌊B ^ 2⌋₊ : ℤ) + 1 ≤ s ⬝ᵥ s := mod_cast long
  exact (Nat.lt_floor_add_one (B ^ 2)).trans_le (by exact_mod_cast integer)

/-! ## The reductions of the lemmas write down their maps -/

section
variable (k : ℕ) {m n t : ℕ} (q : ℕ)

section
variable {ans : AllowedAnswers RAsk} {ok : RAsk.Query → Prop}
  (draw : ∀ (I : Type) [Enumeration I] [Fintype I] (r : ℕ), (drawMod I r).Costs ans ok 1 1 1 ⊤)
include draw

private theorem costs_drawWhere {I : Type} [Enumeration I] [Fintype I] [DecidableEq I] (p : I → Prop)
    [DecidablePred p] :
    (drawWhere p q).Costs ans ok 1 1 1 ⊤ := (draw ..).map fun _ _ => trivial

private theorem costs_firstText (h : n ≤ m) : (firstText k q h).Costs ans ok 1 1 (1 + (1 + (1 + 0))) ⊤ := by
  refine (draw ..).bind fun a _ => .step_bind (.ite (fun _ => .step_bind ?_) fun _ => .pure trivial)
  exact (draw ..).bind fun _ _ => (costs_drawWhere q draw _).bind fun _ _ => .step trivial

private theorem costs_spreadText [NeZero t] (z : Fin n → ℤ) (β₂ : ℚ) :
    (spreadText k q t z β₂).Costs ans ok 1 1 (1 + (1 + (1 + 0))) ⊤ :=
  (draw ..).bind fun _ _ => (costs_drawWhere q draw _).bind fun _ _ =>
    (costs_drawWhere q draw _).bind fun _ _ => .step trivial

private theorem costs_extText [NeZero m] [NeZero n] (h : n ≤ m) (α₂ : ℚ) {choose}
    (hc : choose.Costs ans ok 1 1 1 ⊤) (last) : (extText k q h α₂ choose last).Costs ans ok 1 1 7 ⊤ := by
  refine (costs_firstText k q draw h).bind (r' := 1 + (3 + 0)) fun o _ => ?_
  cases o
  · exact .pure trivial
  · refine hc.bind fun _ _ => .step_bind <| .step_bind <| .step_bind ?_
    exact (costs_spreadText _ q draw _ _).bind fun _ _ => .step_bind (.pure trivial)

end

/-- The program that `extText` writes for the choices `c`, `z`, `σ`. -/
private noncomputable abbrev extProg [NeZero n] (h : n ≤ m) (α₂ : ℚ) (last : (Fin n → Bool) → RProg)
    (c : FirstCoins k n q) (z : Fin n → Bool) (σ : SpreadCoins (k + 1) n q m) : RProg :=
  firstProg h (complete c.vec) c ++ hintProg (k + 1) q z (binU z) (binV (binU z)) α₂ ++
    spreadProg (binVec z) σ (5 * α₂) ++ last z

private theorem sure_firstText {ans : AllowedAnswers RAsk} (h : n ≤ m) : (firstText k q h).Sure ans fun o =>
    ∀ R ∈ o, ∃ c : FirstCoins k n q, firstProg h (complete c.vec) c = R := by
  refine .bind' fun a _ => .step_bind (.ite (fun _ => .step_bind ?_) fun _ => .pure nofun)
  refine .bind' fun s₀ _ => .bind' fun d _ => .step fun R written => ?_
  exact ⟨⟨a, s₀ (), d⟩, Option.some.inj written⟩

private theorem sure_spreadText {ans : AllowedAnswers RAsk} [NeZero t] (z : Fin n → ℤ) (β₂ : ℚ) :
    (spreadText k q t z β₂).Sure ans fun R => ∃ σ : SpreadCoins k n q t, spreadProg z σ β₂ = R :=
  .bind' fun _ _ => .bind' fun _ _ => .bind' fun _ _ => .step ⟨_, rfl⟩

private theorem sure_extText {ans : AllowedAnswers RAsk} [NeZero m] [NeZero n] (h : n ≤ m) (α₂ : ℚ) (choose last) :
    (extText k q h α₂ choose last).Sure ans fun o => ∀ R ∈ o, ∃ (c : FirstCoins k n q) (z : _)
      (σ : SpreadCoins (k + 1) n q m), extProg k q h α₂ last c z σ = R := by
  refine (sure_firstText k q h).bind fun o written => ?_
  obtain _ | first := o
  · exact .pure nofun
  obtain ⟨c, rfl⟩ := written first rfl
  refine .bind' fun z _ => .step_bind <| .step_bind <| .step_bind ?_
  refine (sure_spreadText (k + 1) q _ _).bind fun _ ⟨σ, spread⟩ => .step_bind (.pure fun R written => ⟨c, z, σ, ?_⟩)
  rw [← Option.some.inj written, ← spread]

theorem dist_drawWhere [NeZero q] {I : Type} [Enumeration I] [Fintype I] [DecidableEq I] (p : I → Prop)
    [DecidablePred p] :
    (drawWhere p q).Dist (askLaws realBd realSpec)
    ((uniformLaw (I → ZMod q)).map fun r i => if p i then r i else 0) := by
  refine ((dist_drawMod q).map _).congr ?_
  same_draws [← PMF.map_uniform_injective (Subtype.val_injective (p := p))]

private theorem dist_drawBits (n : ℕ) : (drawBits n).Dist (askLaws realBd realSpec) (uniformLaw _) := by
  have bit : Function.Bijective fun x : ZMod 2 => decide (x = 1) := by decide
  exact ((dist_drawMod 2).map _).congr (PMF.map_uniform_of_bijective (.piMap fun _ => bit))

private theorem uniformLaw_map_unit [NeZero q] :
    ((uniformLaw (Unit → ZMod q)).map (· ())) = uniformLaw (ZMod q) := PMF.map_uniform_apply ()

private theorem dist_firstText [NeZero q] (h : n ≤ m) : (firstText k q h).Dist (askLaws realBd realSpec)
    ((uniformLaw (FirstCoins k n q)).map fun c =>
      if Primitive c.vec then some (firstProg h (complete c.vec) c) else none) := by
  have unread (U a s₀) (d : Fin n → ZMod q) :
      firstProg h U ⟨a, s₀, fun i => if i.1 ≠ 0 then d i else 0⟩ = firstProg (k := k) h U ⟨a, s₀, d⟩ := by
    unfold firstProg
    congr 4 with i <;> by_cases first : i.1 = 0 <;> simp [first]
  refine ((dist_drawMod q).bind fun a _ => Alg.Law.step_bind (a := decide (Primitive a)) (.ite
    (fun _ => .step_bind ((dist_drawMod q).bind fun s₀ _ => (dist_drawWhere q _).map_step _))
    fun _ => .pure _)).congr ?_
  same_draws [← PMF.map_uniform_equiv FirstCoins.equiv, PMF.uniform_prod, ← uniformLaw_map_unit q, unread,
    decide_eq_true_eq] with a
  split_ifs with coprime <;> simp [FirstCoins.equiv, coprime, PMF.map_const']

/-- The map of Lemma 4.8 reads the secrets before the place and the masks after it. -/
private theorem spreadProg_unread (z : Fin n → ℤ) (β₂ : ℚ) (j : Fin t) (s : Fin t × Fin k → ZMod q)
    (u : Fin t × Fin n → ZMod q) : spreadProg z ⟨j, Function.curry fun p => if p.1 < j then s p else 0,
      Function.curry fun p => if j < p.1 then u p else 0⟩ β₂ = spreadProg z ⟨j, s.curry, u.curry⟩ β₂ := by
  have rows : spreadRow z ⟨j, Function.curry fun p => if p.1 < j then s p else 0,
      Function.curry fun p => if j < p.1 then u p else 0⟩ = spreadRow z ⟨j, s.curry, u.curry⟩ := by
    funext a
    rcases a with _ | ⟨i, _⟩ | _
    exacts [rfl, by by_cases before : i < j <;> simp [spreadRow, before], rfl]
  have constants : spreadConst ⟨j, Function.curry fun p => if p.1 < j then s p else 0,
      Function.curry fun p => if j < p.1 then u p else 0⟩ = spreadConst ⟨j, s.curry, u.curry⟩ := by
    funext a
    rcases a with _ | ⟨i, _⟩ | _
    exacts [rfl, by by_cases after : j < i <;> simp [spreadConst, after], rfl]
  rw [spreadProg, rows, constants, spreadProg]

private theorem dist_spreadText [NeZero q] [NeZero t] (z : Fin n → ℤ) (β₂ : ℚ) : (spreadText k q t z β₂).Dist
    (askLaws realBd realSpec) ((uniformLaw (SpreadCoins k n q t)).map (spreadProg z · β₂)) := by
  have place : Function.Bijective fun i : Unit → ZMod t => Fin.ofNat t (i ()).val :=
    Function.bijective_iff_has_inverse.2 ⟨fun j _ => j.1, fun i => funext fun _ => by simp, fun j => by
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt j.2]⟩
  have coins : uniformLaw (SpreadCoins k n q t) = (uniformLaw (Unit → ZMod t)).bind fun i =>
      (uniformLaw (Fin t × Fin k → ZMod q)).bind fun s => (uniformLaw (Fin t × Fin n → ZMod q)).map fun u =>
        ⟨.ofNat t (i ()).val, s.curry, u.curry⟩ := by
    same_draws [← PMF.map_uniform_equiv SpreadCoins.equiv, PMF.uniform_prod,
      ← PMF.map_uniform_equiv (Equiv.curry (Fin t) _ (ZMod q)),
      ← (PMF.map_uniform_of_bijective place : (uniformLaw _).map _ = uniformLaw _)]
  refine ((dist_drawMod t).bind fun i _ => (dist_drawWhere q _).bind fun s _ =>
    (dist_drawWhere q _).map_step _).congr ?_
  simp only [coins, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, spreadProg_unread]

/-- The law of the program that `extText` writes. -/
private noncomputable def extLaw [NeZero q] [NeZero m] [NeZero n] (h : n ≤ m) (α₂ : ℚ) (ν : PMF (Fin n → Bool))
    (last : (Fin n → Bool) → RProg) : PMF (Option RProg) :=
  (uniformLaw (FirstCoins k n q)).bind fun c => if Primitive c.vec then ν.bind fun z =>
    (uniformLaw (SpreadCoins (k + 1) n q m)).map fun σ => some (extProg k q h α₂ last c z σ) else .pure none

variable [NeZero q] [NeZero n] (h : n ≤ m) {α₂ : ℚ} {ν : PMF (Fin n → Bool)} {last : (Fin n → Bool) → RProg}

private theorem dist_extText [NeZero m] {choose} (hc : choose.Dist (askLaws realBd realSpec) ν) :
    (extText k q h α₂ choose last).Dist (askLaws realBd realSpec) (extLaw k q h α₂ ν last) := by
  refine ((dist_firstText k q h).bind (κ := fun o => o.elim (.pure none) fun first => ν.bind fun z =>
    ((uniformLaw (SpreadCoins (k + 1) n q m)).map (spreadProg (binVec z) · (5 * α₂))).map fun spread =>
      some (first ++ hintProg (k + 1) q z (binU z) (binV (binU z)) α₂ ++ spread ++ last z)) fun o _ => ?_).congr ?_
  · cases o
    exacts [.pure _, hc.bind fun z _ => .step_bind <| .step_bind <| .step_bind <|
      (dist_spreadText _ _ _ _).bind fun _ _ => .step_bind (.pure _)]
  · same_draws [extLaw] with c
    split_ifs <;> rfl

private theorem sqrt_five_mul (α₂ : ℚ) : √((5 * α₂ : ℚ) : ℝ) = √5 * √α₂ := by
  push_cast
  exact sqrt_mul (by norm_num) _

variable {F : (Fin n → Bool) → Ext (k + 1) n q m → Measure (Fin m → Pair n q)}

private theorem impl_ext (hα : 0 < α₂) (hF : ∀ z, Impl (last z) getExt get (F z)) (c : FirstCoins k n q) (z σ) :
    Impl (extProg k q h α₂ last c z σ) get get fun x =>
      ((hint (binVec z) (binU z) 2 √α₂ √α₂ (first h c x)).bind fun y =>
        (spread (zGauss (q * (√5 * √α₂)) 0) (binVec z) σ y).toMeasure).bind (F z) := by
  rw [← sqrt_five_mul]
  exact (((impl_firstProg h c).pre (impl_hintProg z hα)).append (impl_spreadProg ..)).append (hF z)

private theorem pull_extLaw [NeZero m] (hα : 0 < α₂) (hF : ∀ z, Impl (last z) getExt get (F z))
    (random : ∀ z, IsRandom (F z)) {T : (Fin m → Pair n q) → ℝ} (hT : IsAcceptanceFunction T) :
    pull (extLaw k q h α₂ ν last) T = fromExt h √α₂ ν fun z => after (F z) T := by
  funext x
  have bounded (o) := abs_le_max_abs_abs ((isAccept_run hT o).mem x).1 ((isAccept_run hT o).mem x).2
  rw [pull_eq_ex _ hT, extLaw, PMF.HasEx.ex_bind, fromExt, afterFirst]
  congr 1 with c
  split_ifs
  · rw [PMF.HasEx.ex_bind]
    congr 1 with z
    have spreads (σ : SpreadCoins (k + 1) n q m) :
        IsRandom fun y => (spread (zGauss (q * (√5 * √α₂)) 0) (binVec z) σ y).toMeasure :=
      .of_countable fun _ => inferInstance
    have hints := (isRandom_hint (binVec z) (binU z) 2 √α₂ √α₂).comp (measurable_first h c)
    have := hints.prob x
    simp only [PMF.ex_map_eq, Option.elim_some, runOn_eq_of_impl (impl_ext k q h hα hF c z _),
      hT.after_bind (hints.bind (spreads _)) (random z), (hT.after (random z)).after_bind hints (spreads _)]
    refine (IsAcceptanceFunction.integral_ex (fun σ => (hT.after (random z)).after (spreads σ)) _).symm.trans ?_
    simp only [after, PMF.integral_eq_ex]
    rfl
  · simp

end

@[poly] theorem brisk_drawWhere {Γ : Ctx} {q : Γ.ι → ℕ} {I : Γ.ι → Type} [∀ i, Enumeration (I i)] [∀ i, Enc (I i)]
    [∀ i, Enc.Injective (I i)]
    {p : ∀ i, I i → Prop} [∀ i, DecidablePred (p i)] (hI : PolyEnum Γ I) (hp : Poly (Γ.all I) fun x => p x.1 x.2.1)
    (hq : Poly Γ q) : Brisk Γ (fun _ => askAns (O := RAns) realBd) fun i => drawWhere (p i) (q i) := by
  poly [drawWhere]

derive_poly drawBits as Brisk (askAns (O := RAns) realBd) given unary n

derive_poly firstText spreadText padText widenText [Function.curry] as Brisk (askAns (O := RAns) realBd)
  given unary k, unary m, unary n, unary t

/-! ## Theorem 4.1 -/

namespace Par

variable (p : Par)

/-- The law of the program that `Par.text` writes. -/
noncomputable def law : PMF (Option RProg) :=
  if p.i = 0 then
    extLaw p.k p.q p.le p.α₂ (uniformLaw _) fun z => toBinProg (p.k + 1) p.m p.q (binVec z) (p.n * (5 * p.α₂))
  else if p.i = 1 then (uniformLaw (ZMod p.q)).bind fun s₀ => (uniformLaw (Fin p.m → ZMod p.q)).bind fun a₀ =>
    (uniformLaw (Fin p.n → Fin (p.k + 1) → ZMod p.q)).map fun C =>
      some (padProg p.k s₀ a₀ ((5 * p.n - 1) * p.α₂) ++ widenProg p.m C (5 * p.α₂))
  else extLaw p.k p.q p.le p.α₂ (.pure fun _ => false) fun _ => toUnifProg (p.k + 1) p.n p.m

theorem dist_text : p.text.Dist (askLaws realBd realSpec) p.law := by
  refine .ite (fun _ => dist_extText _ _ _ (dist_drawBits _)) fun _ => .ite (fun _ => ?_) fun _ =>
    dist_extText _ _ _ (.pure _)
  refine (((dist_drawMod _).bind fun _ _ => (dist_drawMod _).map_step _).bind fun _ _ =>
    ((dist_drawMod _).map_step _).map _).congr ?_
  same_draws [← uniformLaw_map_unit p.q, ← PMF.map_uniform_equiv (Equiv.curry (Fin p.n) _ (ZMod p.q))]

/-- At most seven calls, each a uniform draw. -/
theorem costs_text {ans ok} (h : ∀ (I : Type) [Enumeration I] [Fintype I] (r : ℕ), (drawMod I r).Asks ans ok) :
    p.text.Costs ans ok 1 1 7 ⊤ := by
  have draw (I : Type) [Enumeration I] [Fintype I] (r : ℕ) : (drawMod I r).Costs ans ok 1 1 1 ⊤ :=
    ⟨⟨fun _ _ => trivial, h I r⟩, by simpa using! events_drawMod (I := I) r (.on ans)⟩
  unfold text
  split_ifs
  · exact costs_extText _ _ draw _ _ ((draw ..).map fun _ _ => trivial) _
  · have pad (w) : (padText p.k p.q p.m w).Costs ans ok 1 1 (1 + (1 + 0)) ⊤ :=
      (draw ..).bind fun _ _ => (draw ..).bind fun _ _ => .step trivial
    have widen (w) : (widenText (p.k + 1) p.q p.m p.n w).Costs ans ok 1 1 (1 + 0) ⊤ :=
      (draw ..).bind fun _ _ => .step trivial
    exact (pad _).bind fun _ _ => (widen _).bind fun _ _ => .pure (r := 4) trivial
  · exact costs_extText _ _ draw _ _ (.pure trivial) _

theorem asks_text (ans) : p.text.Asks ans (Sum.elim ⊥ RFits) := (p.costs_text fun _ _ _ r => asks_drawMod r ans).asks

theorem wide_text (ans) {w : ℝ} : p.text.Asks ans (Sum.elim ⊤ (·.1.Above w)) :=
  (p.costs_text fun I _ _ r => wide_drawMod I r ans).asks

variable {p}

private theorem impl_toBin (z) : Impl (toBinProg (p.k + 1) p.m p.q (binVec z) (p.n * (5 * p.α₂))) getExt get
    (toBin (k := p.k + 1) (m := p.m) (n := p.n) (q := p.q) (binVec z) (√p.n * (√5 * √p.α₂))) := by
  have width : √((p.n * (5 * p.α₂) : ℚ) : ℝ) = √p.n * (√5 * √p.α₂) := by
    rw [Rat.cast_mul, Rat.cast_natCast, sqrt_mul p.n.cast_nonneg, sqrt_five_mul]
  exact width ▸ impl_toBinProg ..

private theorem impl_pad (hα : 0 < p.α₂) (s₀ a₀) (C : Fin p.n → Fin (p.k + 1) → ZMod p.q) :
    Impl (padProg p.k s₀ a₀ ((5 * p.n - 1) * p.α₂) ++ widenProg p.m C (5 * p.α₂)) get get fun x =>
      (Measure.pi fun i => pad s₀ (a₀ i) (√(5 * p.n - 1) * √p.α₂) (x i)).bind fun y =>
        Measure.pi fun i : Fin p.m => widen (n := p.n) (q := p.q) C (√5 * √p.α₂) (y i) := by
  have width : √(((5 * p.n - 1) * p.α₂ : ℚ) : ℝ) = √(5 * p.n - 1) * √p.α₂ := by
    push_cast
    exact sqrt_mul (by linarith [(Nat.one_le_cast (α := ℝ)).2 (NeZero.pos p.n)]) _
  rw [← width, ← sqrt_five_mul]
  exact (impl_padProg ..).append (impl_widenProg _ (by positivity))

/-- The programs that are written: they carry out maps between samples, with wide discrete Gaussians. -/
theorem sure_text (hα : 0 < p.α₂) (ans) : p.text.Sure ans fun o => ∀ R ∈ o,
    Impl R get get (runOn (m := p.m) (n := p.k) (q := p.q) (n' := p.n) (q' := p.q) R) ∧ R.Above (p.q ^ 2 * p.α₂) := by
  have five : (p.q ^ 2 * p.α₂ : ℝ) ≤ p.q ^ 2 * (5 * p.α₂ : ℚ) := by
    have : (0 : ℝ) ≤ p.q ^ 2 * p.α₂ := by positivity
    push_cast
    linarith
  have own {R} {K : (Fin p.m → Pair p.k p.q) → Measure (Fin p.m → Pair p.n p.q)} (h : Impl R get get K) :
      Impl R get get (runOn R) := runOn_eq_of_impl h ▸ h
  intro o out R hR
  unfold text at out
  split_ifs at out
  · obtain ⟨c, z, σ, rfl⟩ := sure_extText _ _ _ _ _ _ o out R hR
    exact ⟨own (impl_ext _ _ _ hα impl_toBin c z σ),
      by simp [wide_hintProg z le_rfl, wide_spreadProg _ _ five, toBinProg]⟩
  · obtain ⟨_, ⟨s₀, -, a₀, -, _, -, rfl⟩, _, ⟨C, -, _, -, rfl⟩, rfl⟩ := out
    obtain rfl := Option.some.inj hR
    exact ⟨own (impl_pad hα ..), by simp [padProg, wide_widenProg _ five]⟩
  · obtain ⟨c, z, σ, rfl⟩ := sure_extText _ _ _ _ _ _ o out R hR
    exact ⟨own (impl_ext _ _ _ hα (fun _ => impl_toUnifProg) c z σ),
      by simp [wide_hintProg z le_rfl, wide_spreadProg _ _ five, toUnifProg]⟩

private theorem pull_pad (hα : 0 < p.α₂) (second : p.i = 1) {T : (Fin p.m → Pair p.n p.q) → ℝ} (hT :
    IsAcceptanceFunction T) :
    pull p.law T = after (padAll (k := p.k) (q := p.q) (√(5 * p.n - 1) * √p.α₂))
      (after (widenAll p.n (√5 * √p.α₂)) T) := by
  funext x
  have bounded (o) := abs_le_max_abs_abs ((isAccept_run hT o).mem x).1 ((isAccept_run hT o).mem x).2
  have padded (s₀) (a₀ : Fin p.m → ZMod p.q) : IsRandom fun x : Fin p.m → Pair p.k p.q =>
      .pi fun i => pad s₀ (a₀ i) (√(5 * p.n - 1) * √p.α₂) (x i) := .pi fun _ => isRandom_pad ..
  have widened (C : Fin p.n → Fin (p.k + 1) → ZMod p.q) : IsRandom fun y : Fin p.m → Pair (p.k + 1) p.q =>
      .pi fun i => widen C (√5 * √p.α₂) (y i) := .pi fun _ => isRandom_widen ..
  have test : IsAcceptanceFunction (after (widenAll (k := p.k + 1) p.n (√5 * √p.α₂)) T) :=
    hT.after (isRandom_widenAll _)
  unfold padAll
  rw [pull_eq_ex _ hT, law, ite_eq_right (by omega), ite_eq_left second, test.after_mix fun s₀ => .mix (padded s₀) _]
  simp only [(PMF.Bdd.of_abs_le bounded).hasEx.ex_bind, PMF.ex_map_eq, Option.elim_some,
    runOn_eq_of_impl (impl_pad hα ..), hT.after_bind (padded ..) (widened _), test.after_mix (padded _)]
  congr 1 with s₀
  congr 1 with a₀
  have := (padded s₀ a₀).prob x
  refine (IsAcceptanceFunction.integral_ex (fun C => hT.after (widened C)) _).symm.trans ?_
  simp only [← hT.after_mix widened]
  rfl

theorem pull_law (hα : 0 < p.α₂) {T : (Fin p.m → Pair p.n p.q) → ℝ} (hT : IsAcceptanceFunction T) :
    pull p.law T = afterRed (k := p.k) p.le √p.α₂ p.i T := by
  obtain first | second | third : p.i = 0 ∨ p.i = 1 ∨ p.i = 2 := by omega
  · rw [law, ite_eq_left first, first]
    exact pull_extLaw _ _ _ hα impl_toBin (fun _ => isRandom_toBin ..) hT
  · rw [pull_pad hα second hT, second]
    rfl
  · rw [law, ite_eq_right (by omega), ite_eq_right (by omega), third]
    exact pull_extLaw _ _ _ hα (fun _ => impl_toUnifProg) (fun _ => isRandom_toUnif) hT

@[poly] theorem brisk_text {Γ : Ctx} {p : Γ.ι → Par} (hi : Poly Γ fun x => (p x).i) (hk : PolyU Γ fun x => (p x).k)
    (hm : PolyU Γ fun x => (p x).m) (hn : PolyU Γ fun x => (p x).n) (hq : Poly Γ fun x => (p x).q)
    (hα : Poly Γ fun x => (p x).α₂) : Brisk Γ (fun _ => askAns (O := RAns) realBd) fun x => (p x).text := by
  poly [text, extText]

theorem fast_text : Fast (told (fun p : Par => p.k + p.m) input) (fun _ => realBd) text := by
  let Γ := told (fun p : Par => p.k + p.m) input
  have given : Poly Γ fun p => (UnaryNumber.mk (p.k + p.m), p.i, p.k, p.m, p.n, p.q, p.α₂) := .given
  have hk : PolyU Γ Par.k := .of_le (by poly) given.fst fun _ => Nat.le_add_right ..
  have hm : PolyU Γ Par.m := .of_le (by poly) given.fst fun _ => Nat.le_add_left ..
  have hn : PolyU Γ Par.n := .of_le (by poly) hm Par.le
  have readable : Readable Γ (fun _ => RAns) (fun _ => realBd) fun _ => RFits :=
    ⟨realBd.polyU .var, .pi (.fin (.of_le Poly.var.snd Poly.var.fst.un_leafCount fun p => p.2.2)) .int⟩
  exact .of_brisk (by poly) readable fun p x asked => p.asks_text _ _ asked

end Par

instance : realSpec.Total := ⟨fun x => ⟨realOrc x, realSpec_eq ▸ rfl⟩⟩

/-- BLPRS13 Theorem 4.1; the program carries out `Par.text`. -/
theorem exists_binarySecret : ∃ᵈ s : MadeAfter, BinarySecret s.oalg := by
  have input := Poly.given (x := Par.input)
  obtain ⟨s, hs⟩ := Par.fast_text.exists_untold (input.snd.fst.nat_add input.snd.snd.fst)
  refine ⟨s, s.untold, fun p => (hs p).executes, fun k m n q _ α₂ _ hn h hα => ?_⟩
  have : NeZero n := .of_pos hn
  let p (i : Fin 3) : Par := { i, k, m, n, q, α₂, le := h }
  refine ⟨fun i => (p i).law, fun i => ?_,
    fun i R hR => (Par.sure_text (p := p i) hα _ _ ((p i).dist_text.out hR) R rfl).2, ?_⟩
  · exact (hs (p i)).runs _ _ _ _ ((p i).wide_text _) le_top fun μ hμ => hμ.eq fun f => ((p i).dist_text f).le
  · intro ε δ ζ T hε hε' hδ entropy smooth hT wins
    have : NeZero m := .of_pos (hn.trans h)
    have pull_eq (i) : pull (p i).law T = afterRed (k := k) h √α₂ i T := Par.pull_law (p := p i) hα hT
    simp only [pull_eq]
    exact ⟨fun i => isAccept_afterRed h _ i hT, exists_adv_of_wins h hε hε' hδ entropy smooth hT wins⟩

end QL.BLPRS
