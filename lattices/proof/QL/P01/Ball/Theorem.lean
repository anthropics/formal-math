/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Closings.Written
public import QLStatement.P01.Side.Overview
import QL.P01.PartOneEnd
import QL.Quantum.Long.Closings.Trials
import QL.P01.Ball.Fast
public import QL.Quantum.Long.Closings.Prints
import QL.P01.Part1.Written.Basic
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
import QL.P01.Sampler.Sizes
import QL.Machine.Runs.Halting
import QL.Quantum.Staged.Long.Run
import QL.Quantum.Staged.Long.CTrial
import QL.Quantum.Staged.Written.Uniform
public import QL.P01.Ball.Long
public import QL.P01.Part1.Machine.Circuits
import QL.P01.Part1.Inputs
public import QL.Quantum.GateSets.Wording

/-! # Theorem 26.1 on the trusted machine, in `T(m, β)` steps -/

namespace QL.Ball

open Matrix IntLat QL.Regev QL.Long Program
open scoped Function

public section

theorem _root_.QL.IntLat.IsInput.given {m : ℕ} {G X : Matrix (Fin m) (Fin m) ℤ} {ε} (h : IsInput G X ε) (hm : 1 ≤ m) :
    Given G X ε := ⟨hm, h.form, h.short, h.pos, h.le⟩

instance {m : ℕ} : Enc.Injective (WideInput m) :=
  ⟨fun ⟨G, X, H, u⟩ ⟨G', X', H', u'⟩
    e => by cases Enc.Injective.inj (a₁ := (G, X, H, u)) (a₂ := (G', X', H', u')) e; rfl⟩

private theorem _root_.QL.Sized.le {Γ Δ : Ctx} {φ : Γ.ι → Δ.ι} {Y : Δ.ι → Type} {M W : Δ.ι → ℕ}
    {t : ∀ i, Alg runSig (Y i)} (h : Sized Δ M W t) (hφ : Γ.Le Δ φ) :
    Sized Γ (fun i => M (φ i)) (fun i => W (φ i)) fun i => t (φ i) :=
  have ⟨_, width, _, factor, fits⟩ := h
  ⟨_, width.le hφ, _, factor.le hφ, fun i => fits (φ i)⟩

/-! ### The family of the circuits of Proposition 28.4 -/

variable {E : Type} [Enc E] (range : Pars E → Prop) (ok : ∀ {m}, E × ℚ → WideInput m → Prop) (ϱ : E → ℚ)

/-- The inputs have the property `ok p` and at most `β` bits together with the parameters `p`. -/
abbrev boundedWide : QCtx := bounded range fun i => WideInputs (m := i.1.r) (ok i.1.p) i.1.β i.1.p

/-- The steps for these inputs. -/
abbrev wideSteps : Family (boundedWide range @ok) :=
  ⟨fun i => wideSize i.1.r i.1.β i.1.p.2, fun j => (j.2.1.1.draw (ϱ j.1.1.p.1) j.1.1.p.2 j.1.1.β).step.gram,
    fun j => (j.2.1.1.draw (ϱ j.1.1.p.1) j.1.1.p.2 j.1.1.β).step.c⟩

theorem bounded_wide : Bounded fun i : {i // range i} => WideInputs (m := i.1.r) (ok i.1.p) i.1.β i.1.p :=
  .of fun _ x => (Nat.le_add_right ..).trans x.2.2

theorem poly_input : Poly (boundedWide range @ok).all (·.2.1.1) := Poly.var.of_enc fun _ => rfl

variable {range ok} in
theorem bits_input (j : (boundedWide range @ok).all.ι) : leafCount j.2.1.1 + leafCount j.1.1.p.2 ≤ j.1.1.β :=
  (Nat.add_le_add_left (Nat.le_add_left ..) _).trans j.2.1.2.2

theorem polys_wideSteps : (wideSteps range @ok ϱ).Polys :=
  have ⟨fine, rank, bound, _, eps⟩ := bounded_wide range @ok
  have steps := WideInput.polys_draw (Γ := (boundedWide range @ok).all) (ϱ := fun j => ϱ j.1.1.p.1)
    (fine.ok.poly rank) (fine.ok.poly bound) (fine.ok.poly eps) (poly_input range @ok)
  ⟨polys_wideSize rank bound eps, steps.gram, steps.c⟩

variable (R : ∀ {m} (_ : E) β ε, WideInput m → (wideSize m β ε).OnCosets) (N : ℕ → E → ℕ)

/-- The circuits of Proposition 28.4 over `R` are a family of size and space `N poly(β)`. -/
abbrev WideFamily [Extra] : Prop := (wideSteps range @ok ϱ).Samples (fun i => N i.1.r i.1.p.1)
  (fun j => R j.1.1.p.1 j.1.1.β j.1.1.p.2 j.2.1.1) fun j => (j.2.1.1.G, j.2.1.1.X, j.2.1.1.H)

variable {range ok ϱ R N}

/-- The parameters `m`, `β`, `p` for the input `y`. -/
abbrev WideInput.pars {m β : ℕ} (y : WideInput m) (pos : 1 ≤ m) {p : E × ℚ} (bits : leafCount (y, p) ≤ β) : Pars E :=
  ⟨m, β, p, pos, (y.rank_lt.le.trans (Nat.le_add_right ..)).trans bits,
    ((Nat.le_add_left ..).trans bits).trans (Nat.le_mul_of_pos_left _ (by omega)), trivial⟩

/-- What the circuit `𝒞` reads. -/
theorem poly_read {Γ : Ctx} {m : Γ.ι → ℕ} {y : ∀ i, WideInput (m i)} (h : Poly Γ y) :
    Poly Γ fun i => ((y i).G, (y i).X, (y i).H) :=
  have data := WideInput.poly_fields h
  data.fst.mk (data.snd.fst.mk data.snd.snd.fst)

variable (pos : ∀ {m p} {y : WideInput m}, ok p y → 1 ≤ m)
  (valid : ∀ {m p} {y : WideInput m}, ok p y → Matrix.PosDef y.G ∧ (ratM y.G * y.Sg).PosDef)
  (within : ∀ {m β p} {y : WideInput m} (h : ok p y) (bits : leafCount (y, p) ≤ β), range (y.pars (pos h) bits))
  {ι : Type} {D : ι → Type} [∀ i, Enc (D i)] {d : ∀ i, D i} {m : ι → ℕ} {x : ∀ i, WideInput (m i)} {p : ι → E × ℚ}
  {w : ι → BinaryTree} (ready : Ready d w) (hm : PolyU ((Ctx.given d).on w) m) (hx : Poly ((Ctx.given d).on w) x)
  (hp : Poly ((Ctx.given d).on w) p) (self : ∀ i, ok (p i) (x i)) {S : ι → ℝ}
  (size : Gauge ((Ctx.given d).on w) (fun i => N (m i) (p i).1 + 1) S (Eq on fun i => (m i, (p i).1)))
include within hm hx hp self

/-- The input and the parameters are formed once; the bit length and the content of the input register are read from
them. -/
private theorem formed :
    let Γ := (Ctx.given d).on w
    let Δ := Γ.ext (fun i => WideInput (m i) × E × ℚ) fun i y => y = (x i, p i)
    let j (i : Γ.ι) : (boundedWide range @ok).all.ι := ⟨⟨_, within (self i) le_rfl⟩, ⟨x i, self i, le_rfl⟩, trivial⟩
    (Γ.Le Δ fun i => ⟨i, _, rfl⟩) ∧ (Δ.Le (boundedWide range @ok).par fun d => (j d.1).1) ∧
      (Poly Δ fun d => (j d.1).2.1) ∧ Γ.Le (boundedWide range @ok).all j := by
  intro Γ Δ j
  have once : Γ.Le Δ fun i => ⟨i, _, rfl⟩ := Ctx.Le.refl.cut (P := fun i y => y = (x i, p i)) (hx.mk hp) fun _ => rfl
  have held : Poly Δ fun d => (x d.1, p d.1) := Poly.var.congr (·.2.2)
  have told : Δ.Le (boundedWide range @ok).par fun d => (j d.1).1 :=
    le_bounded hm.weaken held.un_leafCount held.snd
  have given : Poly Δ fun d => (j d.1).2.1 := held.fst.of_enc fun _ => rfl
  have both : Δ.Le (boundedWide range @ok).all fun d => j d.1 := told.cut given fun _ => trivial
  exact ⟨once, told, given, once.trans both⟩

include size valid ready

/-- ONE program runs the circuit on the input `x i` and writes the sample. -/
theorem WideFamily.exists_runs [Enc.Injective E] (h : WideFamily range @ok ϱ @R N) :
    ∃ᵈ (P : Long.Source) (C : ℕ), ∃ plans, ∀ i, ∀ C' ≥ C,
      CircuitGiven P.prog plans (d i) (wideCircuits (ok (p i)) (p i).1 (ϱ (p i).1) (p i).2 (R (p i).1 · _) (x i))
        (S i * · ^ C') (S i * · ^ C')
        (Program.Samples (d i) C' id (gaussInts (x i).G (x i).Sg (x i).c).prob (p i).2) := by
  let j i : (boundedWide range @ok).all.ι := ⟨⟨_, within (self i) le_rfl⟩, ⟨x i, self i, le_rfl⟩, trivial⟩
  obtain ⟨once, told, given, -⟩ := formed pos within hm hx hp self
  obtain ⟨trial, stream, read, feas, sized, small, tells, host, spec⟩ :=
    Family.Samples.exists_runs (A := fun i => WideInput i.1.r) h (bounded_wide range @ok).fine (poly_input range @ok)
      poly_read told given
  replace size := size.apart (same' := Eq on fun i => (j i).1) fun _ _ =>
    congrArg fun i : {i // range i} => (i.1.r, i.1.p.1)
  choose runs member near _ using fun i => spec ⟨i, _, rfl⟩
  have law i := (runs i).runsOn.hasLaw
  have brief := small.le once
  obtain ⟨e, short⟩ := exists_short (x := d) (Exists.imp (fun _ h => ⟨h.1, h.2⟩) brief)
  obtain ⟨P, C, plans, closed⟩ := exists_runsCircuit ready size size (fun _ => le_rfl) (feas.le once) (sized.le once)
    runs (fun _ _ same => tells ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ same) law brief
  refine ⟨P, max C e, plans, fun i C' hC => (closed i C' (le_of_max_le_left hC)).imp
    (Set.singleton_subset_iff.2 ⟨self i, member i⟩) ?_⟩
  rintro _ rfl
  obtain ⟨form, wide⟩ := valid (self i)
  refine samples_map (short C' (le_of_max_le_right hC) i) ?_
  rw [← WideInput.law_draw form wide]
  exact near i

/-- ONE program lists the unitary circuits over the gates `𝒢`, and ONE deterministic classical program writes the
circuit for the input `x i`. -/
theorem WideFamily.exists_writes [Extra] {𝒢 : GateSet} [Extra.In 𝒢] {table : BinaryTree} (words : 𝒢.Worded table)
    (h : WideFamily range @ok ϱ @R N) :
    ∃ᵈ (L : Tape.Source) (P : Printer) (C : ℕ), ∃ F : SamplerFamily 𝒢 E wideSize, ∀ C' ≥ C,
      (∀ m e ε, SuperposesWide L.det F C' (ok (m := m) (e, ε)) e (ϱ e) ε (R e · ε)) ∧ ∀ i,
        WritesCircuit P.prog (d i) (S i * · ^ C') _ (wideGates F (leafCount (x i, p i)) (p i).1 (p i).2 (x i)) := by
  obtain ⟨L, C₂, F, q, hq, gates, H⟩ := exists_family words (bounded_wide range @ok) (s := wideSize) h
    (poly_input range @ok) poly_read
    fun j => (j.2.1.1.le_leafCount j.1.1.one_le).trans (le_of_add_le_left (bits_input j))
  let j i : (boundedWide range @ok).all.ι := ⟨⟨_, within (self i) le_rfl⟩, ⟨x i, self i, le_rfl⟩, trivial⟩
  obtain ⟨w', o, -, given, -⟩ := ready
  have read := given.trans (formed pos within hm hx hp self).2.2.2
  have ⟨_, _, hn, factor, le⟩ := size
  replace size : Gauge ((onWritten d).on w') (fun q => N (m q.1.1) (p q.1.1).1 + 1) (fun q => S q.1.1) :=
    ⟨_, _, ⟨hn.1.le given, nofun⟩, factor.le given, fun _ => le _⟩
  have width := (bounded_wide range @ok).fine.ok.poly (polys_wideSteps range @ok ϱ).outWidth.toPoly
  obtain ⟨P, C, prints⟩ := o.prints ((gates.fst.mk ((Lng.small width).mk gates.snd)).le read) size
  obtain ⟨C₁, short⟩ := o.exists_mul_le size (hq.le read)
  refine ⟨L, P, max (max C C₁) C₂, F, fun C' le => ⟨fun m e ε β y => ?_, fun i _ input ⟨rfl, gives⟩ => ?_⟩⟩
  · let j : (boundedWide range @ok).all.ι := ⟨⟨_, within y.2.1 y.2.2⟩, y, trivial⟩
    obtain ⟨listed, -, -, carries, prepares⟩ := H j
    obtain ⟨form, wide⟩ := valid y.2.1
    have law : (fun v => gaussProb y.1.G y.1.Sg y.1.c {v}) = (gaussInts y.1.G y.1.Sg y.1.c).real :=
      funext fun _ => (gaussProb_eq form wide ..).trans (PMF.pr_singleton ..)
    refine ⟨carries, ?_, Common.InTurn.mono listed
      (pow_le_pow_right₀ (by linarith [β.cast_nonneg (α := ℝ)]) (le_of_max_le_right le))⟩
    rw [law, ← WideInput.law_draw form wide]
    exact prepares
  · obtain ⟨T, time, halts, printed⟩ := prints C' (by omega) ⟨(i, input), rfl, gives⟩
    obtain ⟨-, length_le, qubits_le, -⟩ := H (j i)
    have within := short C' (by omega) ⟨(i, input), rfl, gives⟩
    exact ⟨T, time, halts, printed, le_trans (mod_cast length_le) within, le_trans (mod_cast qubits_le) within⟩

end

/-- Theorem 26.1 (a), as printed. -/
public theorem exists_closeVectors : ∃ᵈ (P : Long.Source) (C : ℕ), ∀ C' ≥ C, CloseVectors P.prog C' := by
  obtain ⟨hm, data, hε⟩ := Aim.read
  have given (p : Aim) := p.ok.given p.hm
  let range (ε : ℚ) (_ : ℕ) := 0 < ε ∧ ε ≤ 1 / 2
  obtain ⟨rank, bound, error⟩ := poly_ranked (ok := range)
  let D (i : Par range) := DecoderData i.r i.β
  have held : Poly (holding D).all fun j => (j.2.1.G, j.2.1.W, j.2.1.t) := Poly.var.of_enc fun _ => rfl
  have circuit := CTrial.close (fine_holding (X := D) fun _ x => x.bits) rank bound error held.fst held.snd.fst
    held.snd.snd (fun j => have h := j.2.1.input j.1.one_le j.1.le; ⟨h.one_le, h.form, h.short, j.1.ok.1, j.1.ok.2⟩)
    (·.2.1.bits)
  let β (p : Aim) := leafCount (p.G, p.X, p.t) + leafCount p.ε
  have bits (p : Aim) : leafCount (p.G, p.X, p.t) ≤ β p := Nat.le_add_right ..
  have rank_le (p : Aim) : p.m ≤ β p := (rows_le_leafCount p.G).trans (le_of_add_le_left (bits p))
  let par (p : Aim) : Par range := ⟨p.m, β p, p.ε, p.hm, rank_le p, by unfold β; omega, p.ok.pos, p.ok.le⟩
  let x (p : Aim) : D (par p) := ⟨p.G, p.X, p.t, bits p, p.ok.form, p.ok.short⟩
  have size := gauge_front 147 hm hm.un_succ (·.hm) (fun p => ⟨p.m.succ_pos, le_rfl⟩)
    (same := Eq on par) (blind := fun _ _ => congrArg fun i : Par range => (i.r + 1, i.r))
  choose μ law sure all using fun p => (given p).close_spec (bits p)
  obtain ⟨P, C, plans, H⟩ := exists_circuitGiven (X := D) (N := fun i => Sieve.parN (i.r + 1) (147 * i.r ^ 2))
    (R := fun i x => closeTrial x.G x.W x.t i.β i.p) circuit (PolyDec.pi (.fin rank.weaken) .int).list .now (par := par)
    hm (data.un_leafCount.un_add hε.un_leafCount) hε (x := x) (data.of_enc fun _ => rfl) (by exact size)
    (μ := μ) (by exact law)
  refine ⟨P, C, fun C' hC => ⟨plans, fun m hm G X ε t ok => ?_⟩⟩
  let p : Aim := ⟨⟨m, G, X, ε, hm, ok⟩, t⟩
  refine (H p C' hC).imp (Set.singleton_subset_iff.2 ⟨x p, rfl, rfl⟩) ?_
  rintro _ rfl
  exact oneSided_map (sure p) (all p)

/-- Overview, Organization, Parts 1 and 4: decoding from the Gram matrix alone. -/
public theorem decodesFromGram {A P P' C₀ C e} (dual : ThmShortDual A (TT C)) (short : ShortData e)
    (decoder : ∀ C' ≥ C₀, ThmDecoder P (TT C')) (lists : ∀ C' ≥ C₀, CloseVectors P' C') (le : C₀ * (e + 2) ≤ C) :
    DecodesFromGram A P P' C e := by
  have le' : C₀ ≤ C := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans le
  refine ⟨dual, short, decoder C le', lists C le', fun m hm G χ ε t ok => ?_⟩
  have decodes := ReturnsGiven.after (S := front m) (fun κ input given =>
    ((decoder C₀ le_rfl).choose_spec m hm G χ ε t ok κ input given).2) (by positivity) (short.after ok _) le
  have listed := ReturnsGiven.after (S := front m) (fun κ input given =>
    ((lists C₀ le_rfl).choose_spec m hm G χ ε t ok κ input given).2) (by positivity) (short.after ok _) le
  refine ⟨decodes.imp fun _ ⟨sure, found⟩ => ⟨sure, fun v near => (found v near).2⟩,
    listed.imp fun μ ⟨sure, complete⟩ => ⟨sure.trans (μ.pr_mono ?_), complete⟩⟩
  rintro _ ⟨l, output, -, near⟩
  exact ⟨l, output, near⟩

/-- Proof of Theorem 26.1 (b): the circuits of Proposition 28.4 for all parameters; `𝒞₀` is the circuit of Corollary
27.2 for `R₁ = 12 m` and `ε²/2⁸`. -/
private theorem narrowFamily [Extra] [Extra.Had] : WideFamily (E := Unit) ⊤ (fun p => IsNarrowInput p.2) (fun _ => 1)
    (fun _ => narrowDecoding) fun m _ => Sieve.parN (m + 1) (147 * m ^ 2) := by
  let ok {m} (p : Unit × ℚ) (y : WideInput m) := IsNarrowInput p.2 y
  let ι := (boundedWide ⊤ @ok).all.ι
  let y (j : ι) : WideInput j.1.1.r := j.2.1.1
  let ε (j : ι) : ℚ := j.1.1.p.2
  obtain ⟨fine, rank, bound, -, eps⟩ := bounded_wide ⊤ @ok
  have steps := polys_wideSteps ⊤ @ok fun _ => 1
  have narrow (j : ι) : IsNarrowInput (ε j) (y j) := j.2.1.2.1
  have valid (j : ι) := WideInput.valid_draw (ϱ := 1) (narrow j).rank (narrow j).form (by norm_num) le_rfl
    (narrow j).eps (by simpa using (narrow j).wide) (bits_input j)
  have given (j : ι) : Given (y j).G (y j).X (ε j) :=
    ⟨(narrow j).rank, (narrow j).form, (narrow j).short, (narrow j).eps.1, (narrow j).eps.2⟩
  have input (j : ι) t :=
    (given j).input (WideInput.bitlen_target_le (ε := ε j) (le_of_add_le_left (bits_input j)) t)
  have copies :=
    Poly.parN rank.un_succ ((Poly.const 147).rat_mul (rank.toPoly.rat_natCast.rat_pow (.const (UnaryNumber.mk 2))))
  refine samples_wide (C₀ := fun j t => oneDecoderTrial (y j).G (y j).X t _ _ _) steps fine copies
    (fun _ => le_rfl) (poly_read (poly_input ⊤ @ok)) (·.snd.snd) (valid · |>.step)
    (fun j _ => (valid j).samples) fun cosets known target => ⟨?_, fun p => ?_⟩
  · exact ctrial_oneDecoder cosets rank (steps.toPolys.un_decBits bound)
      ((eps.rat_pow (.const (UnaryNumber.mk 2))).rat_div (.const _)) known.fst known.snd.fst target fun p =>
        input p.1.1 p.2.1
  · exact (input p.1.1 p.2.1).listing_one (div_pos (pow_pos (given p.1.1).eps_pos 2) (by norm_num))

/-- The inputs of Theorem 26.1 (b). -/
private structure NarrowInp : Type extends Inp where
  Sg : Matrix (Fin m) (Fin m) ℚ
  c : Fin m → ℚ
  wide : IsWideFor G Sg ε √(8 * Real.pi)

/-- Theorem 26.1 (b), as printed. -/
public theorem exists_narrowSamples {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) :
    ∃ᵈ (W : Printer) (L : Tape.Source) (P : Long.Source) (C : ℕ), ∀ C' ≥ C, NarrowSamples P.prog C' 𝒢 W.prog L.det := by
  have input := Poly.given (x := fun p : NarrowInp => (p.G, p.X, p.ε, p.Sg, p.c))
  have hm := input.fst.enum_of_matrix.un
  let x (p : NarrowInp) := WideInput.of p.G p.X p.Sg p.c
  have rest := input.snd.snd
  have hx := WideInput.poly_of hm input.fst input.snd.fst rest.snd.fst rest.snd.snd
  have hp := (Poly.const ()).mk rest.fst
  have self (p : NarrowInp) : IsNarrowInput p.ε (x p) :=
    ⟨p.hm, p.ok.form, p.ok.short, ⟨p.ok.pos, p.ok.le⟩, (WideInput.of_Sg p.ok.form).symm ▸ p.wide⟩
  have size := gauge_front 147 hm hm.un_succ (·.hm) (fun p => ⟨p.m.succ_pos, le_rfl⟩)
    (same := Eq on fun p : NarrowInp => (p.m, ())) (blind := fun _ _ => congrArg fun i : ℕ × Unit => (i.1 + 1, i.1))
  have valid {m} {p : Unit × ℚ} {y : WideInput m} (h : IsNarrowInput p.2 y) := And.intro h.form h.wide.posDef
  obtain ⟨P, C, plans, H⟩ := narrowFamily.exists_runs (·.rank) valid (fun _ _ => trivial)
    (d := fun p : NarrowInp => (p.G, p.X, p.ε, p.Sg, p.c)) .now hm hx hp self (by exact size)
  let := 𝒢.extra
  have := words.had
  obtain ⟨L, W, D, F, written⟩ := narrowFamily.exists_writes (·.rank) valid (fun _ _ => trivial)
    (d := fun p : NarrowInp => (p.G, p.X, p.ε, p.Sg, p.c)) .now hm hx hp self (by exact size) words
  refine ⟨W, L, P, max C D, fun C' hC => ?_⟩
  obtain ⟨superposes, writes⟩ := written C' (le_of_max_le_right hC)
  refine ⟨F, fun m => superposes m (), plans, fun m hm G X ε Sg c ok wide => ?_⟩
  let p : NarrowInp := ⟨⟨m, G, X, ε, hm, ok⟩, Sg, c, wide⟩
  refine ⟨self p, (H p _ (le_of_max_le_left hC)).imp subset_rfl fun _ ⟨short, close⟩ => ⟨short, fun A => ?_⟩,
    writes p⟩
  rw [WideInput.of_Sg ok.form, WideInput.of_c ok.form] at close
  rw [gaussProb_eq ok.form wide.posDef]
  exact close A

end QL.Ball
