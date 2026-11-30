/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Iterate.Bits
public import QL.Given.Programs.Stepwise
import QL.Algo.Problems.NonAdaptive
import QL.Close.Short.ToPoly
import QL.Close.Short.FP
import QL.Data.Read.Spells

/-! # Paper 2, Proposition B.2: choices that are made by programs -/

public section

namespace QL.P02

open Real Alg Common

/-- The algorithms use the numbers of `R`, and procedures that draw from its laws. -/
@[expose] def Precision.Realized (R : Precision) [Rounding] : Prop := ∀ {n} (J : Job n), J.Ok →
  J.choices.toFigures = R.figures J ∧ J.choices.toLots.Dist (R.laws J)

section
variable {α γ : Type} [Enc α] [Enc γ] [Dec γ]

variable (γ) in
/-- The program `W` without oracle as a procedure. -/
@[expose] noncomputable def _root_.QL.Common.PolyOracleProgram.alone (W : PolyOracleProgram) (u : ℕ) (x : α) :
    Alg coinSig (Option γ) :=
  (W.stepwise γ (fun _ : Unit => Unit) u x).via (fun _ => W.wide u x) fun _ => .pure none

theorem _root_.QL.Common.PolyOracleProgram.Returns.dist_alone {W : PolyOracleProgram} {u : ℕ} {x : α}
    {Φ : PMF (Option γ) → Prop} (h : W.Returns u x Φ) : ∃ μ, Φ μ ∧ (W.alone γ u x).Dist .fair μ := by
  let silent : RandomFunction Unit fun _ => Unit := fun _ => .pure none
  obtain ⟨μ, good, output⟩ := h.output _ _ (gives_wordsOf x) (silent.onWords _) fun _ _ => nofun
  have law : W.law γ u x silent = μ :=
    PMF.ext_some fun y => (PolyOracleProgram.prob_says h.halts y).symm.trans (output y)
  exact ⟨μ, good, law ▸ (PolyOracleProgram.dist_stepwise (bd := fun _ => W.wide u x) (𝒪 := silent) fun _ => le_rfl).via
    (L' := .fair) (fun _ => .ask rfl) fun _ _ => .pure _⟩

theorem _root_.QL.Common.PolyOracleProgram.runAlone_alone {W : PolyOracleProgram} {u : ℕ} {x : α}
    (halts : W.Halts u x) :
    W.RunAlone u x (W.alone γ u x) :=
  ⟨_, W.runAs_stepwise halts, rfl⟩

/-- `PolyOracleProgram.alone`, where `d` stands for a missing output. -/
private noncomputable def coinText (W : PolyOracleProgram) (u : ℕ) (x : α) (d : γ) : Alg coinSig γ :=
  (W.alone γ u x).bind fun o => .pure (o.getD d)

private theorem dist_coinText {W : PolyOracleProgram} {u : ℕ} {x : α} {μ : PMF γ} (h : W.Returns u x (· = μ.map some))
    (d : γ) :
    (coinText W u x d).Dist .fair μ := by
  obtain ⟨_, rfl, run⟩ := h.dist_alone
  exact (run.map _).congr (by rw [PMF.map_comp]; exact PMF.map_id _)

end

section
variable {Γ : Ctx} {n : Γ.ι → ℕ} {J : ∀ i, Job (n i)} {A : Type} [Enc A] {a : Γ.ι → A}

local_rules Par.Given Job.Given

theorem Job.Given.told (hJ : Job.Given Γ J) : PolyU Γ fun i => (J i).told := by poly

theorem Job.Given.written (hJ : Job.Given Γ J) : Poly Γ fun i => (J i).written := by poly

private theorem Calculates.poly {V} {β : Type} [Enc β] {f : ∀ {n}, Job n → A → β} (h : Calculates V f)
    (hJ : Job.Given Γ J) (ha : Poly Γ a) : Poly Γ fun i => f (J i) (a i) :=
  (FPBy.poly h).le (Poly.le_given (φ := fun i => (⟨J i, hJ.ok i, a i⟩ : Request A))
    ((Poly.unary hJ.told).mk (hJ.written.mk ha)))

theorem _root_.QL.Common.PolyOracleProgram.brisk_alone (W : PolyOracleProgram) {u : Γ.ι → ℕ} {α γ : Γ.ι → Type}
    [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Dec (γ i)] {x : ∀ i, α i} (hu : PolyU Γ u) (hx : Poly Γ x)
    (hγ : PolyDec Γ γ) :
    Brisk Γ (fun _ => ⊤) fun i => W.alone (γ i) (u i) (x i) :=
  (W.fast_stepwise hu hx .unit hγ ⟨(W.poly_wide hu hx).weaken, .unit⟩).coin_via (.pure .none)

private theorem Job.Given.coinText (hJ : Job.Given Γ J) (W : PolyOracleProgram) {u : Γ.ι → ℕ} {γ : Γ.ι → Type}
    [∀ i, Enc (γ i)] [∀ i, Dec (γ i)] {d : ∀ i, γ i} (hu : PolyU Γ u) (ha : Poly Γ a) (hγ : PolyDec Γ γ)
    (hd : Poly Γ d) :
    Brisk Γ (fun _ => ⊤) fun i => coinText W ((J i).told + u i) ((J i).written, a i) (d i) :=
  .bind (W.brisk_alone (hJ.told.un_add hu) (hJ.written.mk ha) hγ) (.pure (.option_getD .var hd.weaken))

end

/-- What is written of an input, and a bound for `told` in unary, give all that the running times need. -/
theorem Job.Given.of_written {Γ : Ctx} {n : Γ.ι → ℕ} {J : ∀ i, Job (n i)} {u : Γ.ι → ℕ} (hu : PolyU Γ u)
    (le : ∀ i, (J i).told ≤ u i) (h : Poly Γ fun i => (J i).written) (ok : ∀ i, (J i).Ok) : Job.Given Γ J := by
  have unary {a : Γ.ι → ℕ} (ha : Poly Γ a)
      (a_le : ∀ i, a i ≤ n i + (J i).k + (J i).m + (J i).p + (J i).j + ⌈(J i).ε⁻¹⌉₊) : PolyU Γ a :=
    .of_bd ha (hu.bd.of_le fun i => (a_le i).trans (le i))
  have naturals : Poly Γ fun i => (n i, (J i).k, (J i).m, (J i).q, (J i).p, (J i).j) := h.fst
  have rationals : Poly Γ fun i => ((J i).α, (J i).δ, (J i).ε, (J i).ε₁, (J i).ϱ) := h.snd.fst
  have last : Poly Γ fun i => ((J i).q, (J i).p, (J i).j) := naturals.snd.snd.snd
  have errors : Poly Γ fun i => ((J i).ε, (J i).ε₁, (J i).ϱ) := rationals.snd.snd
  have hj : PolyU Γ fun i => (J i).j := unary last.snd.snd fun _ => by omega
  exact Par.Given.withBasis (hB := h.snd.snd) (hϱ := errors.snd.snd) (ok := ok) (hj := hj)
    (fromLongest := fun le _ => hj.le le)
    { hn := unary naturals.fst fun _ => by omega
      hk := unary naturals.snd.fst fun _ => by omega
      hm := unary naturals.snd.snd.fst fun _ => by omega
      hq := last.fst
      hp := unary last.snd.fst fun _ => by omega
      hα := rationals.fst
      hδ := rationals.snd.fst
      hε := errors.fst
      hε₁ := errors.snd.fst
      inv := hu.bd.of_le fun i => le_add_self.trans (le i)
      nums i := (ok i).toNums }

private theorem exists_calculates {A : Type} [Enc A] {β : Type} [Enc β] {f : ∀ {n}, Job n → A → β}
    (h : ∀ {Γ : Ctx} {n : Γ.ι → ℕ} {J : ∀ i, Job (n i)} {a}, Job.Given Γ J → Poly Γ a → Poly Γ fun i => f (J i) (a i)) :
    ∃ V, Calculates V f :=
  have input := Poly.given (x := fun z : Request A => (unary z.J.told, z.J.written, z.arg))
  have ⟨V, C, computes⟩ :=
    (h (.of_written (.of_unary input.fst) (fun _ => le_rfl) input.snd.fst (·.ok)) input.snd.snd).fp
  ⟨(V, C), computes⟩

private theorem exists_drawsFrom {A : Type} [Enc A] {u : A → ℕ} {β : ∀ {n}, Job n → Type} [∀ {n} (J : Job n), Enc (β J)]
    [∀ {n} (J : Job n), Enc.Injective (β J)] {μ : ∀ {n} (J : Job n), A → PMF (β J)}
    {t : ∀ {n} (J : Job n), A → Alg coinSig (β J)}
    (dist : ∀ {n} (J : Job n) a, (t J a).Dist .fair (μ J a))
    (h : ∀ {Γ : Ctx} {n : Γ.ι → ℕ} {J : ∀ i, Job (n i)} {a}, Job.Given Γ J → Poly Γ a → (PBd Γ fun i => u (a i)) →
      Brisk Γ (fun _ => ⊤) fun i => t (J i) (a i)) : ∃ W, DrawsFrom W u μ := by
  have input := Poly.given (x := fun z : Request A => (UnaryNumber.mk (z.J.told + u z.arg), z.J.written, z.arg))
  have told : PolyU (.given _) fun z : Request A => z.J.told + u z.arg := Poly.fst input
  have drawn := h (a := Request.arg) (.of_written told (fun _ => le_self_add) input.snd.fst (·.ok)) input.snd.snd
    (told.bd.of_le fun _ => le_add_self)
  obtain ⟨s, returns⟩ := Brisk.exists_returns (t := fun z : Request A => (t z.J z.arg).bind fun y => .pure (some y))
    (.bind drawn (.pure (.some .var)))
  exact ⟨s.oalg, fun z => returns z _ ((dist z.J z.arg).map _)⟩

/-- A witness: there are choices that the changes (i)–(iv) allow and that programs compute and draw. -/
theorem Precision.exists_allowed : ∃ (R : Precision) (W : Makers), R.Allowed ∧ R.ComputedBy W := by
  let := Rounding.bits
  obtain ⟨_, reals⟩ := exists_calculates (f := fun J (_ : Unit) => let c := J.bits
    [c.A.χ₀, c.A.h, c.A.τ, c.A.top, c.floor, c.sigmaUp, c.rhoUp]) fun hJ _ => hJ.computed_bits.reals
  obtain ⟨_, counts⟩ := exists_calculates (f := fun J (_ : Unit) => let c := J.bits; [c.count, c.tests, c.runs])
    fun hJ _ => .share hJ.computed_bits.reals hJ.weaken.computed_bits.counts
  obtain ⟨_, s⟩ := exists_calculates (f := fun J => J.bits.A.s) fun hJ => hJ.computed_bits.s
  obtain ⟨_, start⟩ := exists_calculates (f := fun J => J.bits.A.start) fun hJ => hJ.computed_bits.start
  obtain ⟨_, path⟩ := exists_calculates (f := fun J => J.bits.A.path) fun hJ => hJ.computed_bits.path
  obtain ⟨_, batches⟩ := exists_calculates (f := fun J p => unary (J.bits.A.batches p)) fun hJ ha =>
    .unary (hJ.computed_bits.batches ha)
  obtain ⟨_, size⟩ := exists_calculates (f := fun J (x : ℚ × ℚ) => J.bits.A.size x.1 x.2) fun hJ ha =>
    hJ.computed_bits.size ha.fst ha.snd
  obtain ⟨_, tries⟩ := exists_calculates (f := fun J N => unary (J.bits.A.tries N)) fun hJ ha =>
    .unary (hJ.computed_bits.tries ha)
  obtain ⟨_, factor⟩ := exists_drawsFrom (u := (⌈·⌉₊)) (fun J => J.dist_laws.factor) fun hJ ha bd =>
    hJ.computed_bits.factor ha bd
  obtain ⟨_, noise⟩ := exists_drawsFrom (u := 0) (fun J => J.dist_laws.noise) fun hJ ha _ => hJ.computed_bits.noise ha
  obtain ⟨_, bit⟩ := exists_drawsFrom (u := 0) (fun J (_ : Unit) => J.dist_laws.bit) fun hJ _ _ => hJ.computed_bits.bit
  obtain ⟨_, rerand⟩ := exists_drawsFrom (u := 0) (fun J (_ : Unit) => J.dist_laws.rerand) fun hJ _ _ =>
    hJ.computed_bits.rerand
  obtain ⟨_, onX⟩ := exists_drawsFrom (u := 0) (fun J => J.dist_laws.onX) fun hJ ha _ => hJ.computed_bits.onX ha
  obtain ⟨_, onG⟩ := exists_drawsFrom (u := (·.1)) (fun J (x : ℕ × ℚ) => J.dist_laws.onG x.1 x.2) fun hJ ha bd =>
    hJ.computed_bits.onG (.of_bd ha.fst bd) ha.snd
  exact ⟨⟨fun J => J.bits.toFigures, Job.laws⟩, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    fun _ ok => ⟨ok.changeReal, ok.allowed_laws⟩,
    { reals, counts, s, start, path, batches, size, tries, factor, noise, bit, rerand, onX, onG }⟩

/-- Choices that are made by programs are choices of the algorithms. -/
theorem Precision.exists_rounding {R : Precision} (W : Makers) (allowed : R.Allowed) (computed : R.ComputedBy W) :
    ∃ _ : Rounding, Rounding.Fast ∧ R.Realized ∧ Rounding.RunBy W := by
  obtain ⟨reals, counts, s, start, path, batches, size, tries, factor, noise, bit, rerand, onX, onG⟩ := computed
  let : Rounding := ⟨fun J =>
    { R.figures J with
      factor h := coinText W.factor (J.told + ⌈h⌉₊) (J.written, h) 0
      noise χ := coinText W.noise (J.told + 0) (J.written, χ) 0
      bit := coinText W.bit (J.told + 0) (J.written, ()) false
      rerand := coinText W.rerand (J.told + 0) (J.written, ()) 0
      onX r := coinText W.onX (J.told + 0) (J.written, r) 0
      onG l s := coinText W.onG (J.told + l) (J.written, l, s) 0 }⟩
  have realized : R.Realized := fun J ok => .intro rfl
    { factor h := dist_coinText (factor ⟨J, ok, h⟩) _
      noise χ := dist_coinText (noise ⟨J, ok, χ⟩) _
      bit := dist_coinText (bit ⟨J, ok, ()⟩) _
      rerand := dist_coinText (rerand ⟨J, ok, ()⟩) _
      onX r := dist_coinText (onX ⟨J, ok, r⟩) _
      onG l s := dist_coinText (onG ⟨J, ok, l, s⟩) _ }
  have runs : Rounding.RunBy W := fun J ok =>
    ⟨fun h => ⟨_, _, PolyOracleProgram.runAlone_alone (factor ⟨J, ok, h⟩).halts, rfl⟩,
      fun χ => ⟨_, _, PolyOracleProgram.runAlone_alone (noise ⟨J, ok, χ⟩).halts, rfl⟩,
      ⟨_, _, PolyOracleProgram.runAlone_alone (bit ⟨J, ok, ()⟩).halts, rfl⟩,
      ⟨_, _, PolyOracleProgram.runAlone_alone (rerand ⟨J, ok, ()⟩).halts, rfl⟩,
      fun r => ⟨_, _, PolyOracleProgram.runAlone_alone (onX ⟨J, ok, r⟩).halts, rfl⟩,
      fun l s => ⟨_, _, PolyOracleProgram.runAlone_alone (onG ⟨J, ok, l, s⟩).halts, rfl⟩⟩
  refine ⟨_, { allowed ok := ⟨(allowed _ ok).1, _, (realized _ ok).2, (allowed _ ok).2⟩, computed hJ := ?_ }, realized,
    runs⟩
  have coef := PolyDec.pi (.fin hJ.hB.un_length) .int
  have none := Poly.pi_zero (.fin hJ.hB.un_length) (.const (0 : ℤ))
  have residues := PolyDec.pi (.fin hJ.hk) (.zmod hJ.hq)
  have origin := Poly.pi_zero (.fin hJ.hk) (Poly.zmod_zero hJ.hq)
  exact
    { reals := reals.poly hJ (.const ())
      counts _ := counts.poly hJ (.const ())
      s := s.poly hJ
      start := start.poly hJ
      path := path.poly hJ
      batches hx := .of_unary (batches.poly hJ hx)
      size hx hy := size.poly hJ (hx.mk hy)
      tries hN := .of_unary (tries.poly hJ hN)
      factor hh bd := hJ.coinText W.factor (.of_bd hh.rat_natCeil bd) hh .rat (.const 0)
      noise hx := hJ.coinText W.noise (.un_const 0) hx .rat (.const 0)
      bit := hJ.coinText W.bit (.un_const 0) .unit .bool (.const false)
      rerand := hJ.coinText W.rerand (.un_const 0) .unit ((PolyDec.pi (.fin hJ.hm) residues).prod residues)
        ((Poly.pi_zero (.fin hJ.hm) origin).mk origin)
      onX hx := hJ.coinText W.onX (.un_const 0) hx coef none
      onG hl hx := hJ.coinText W.onG hl (hl.toPoly.mk hx) coef none }

end QL.P02
