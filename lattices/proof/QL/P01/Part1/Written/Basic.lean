/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Written.Gates
public import QLStatement.P01.Circuits.PartOne
public import QL.P01.LongCircuits.Sampler
public import QLStatement.Base.Tie.Circuit.Applied
import QL.P01.Part1.Written.Words
import QL.P01.Part1.Inputs
import QL.P01.LongCircuits.Draws
import QL.P01.LongCircuits.Bridge
import QL.P01.Part1Summands
import QL.Quantum.Staged.Written.Applied
import QL.Data.Sizes.Rules
import QL.P01.Sieve.Group.Params
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
import QL.Quantum.Staged.Long.CTrial
public import QLStatement.P01.Circuits.Space
public import QL.Quantum.Staged.LongRules.Uniform
public import QL.Close.Long.Hosted
import QL.Data.ZModule.Span

/-! # The circuits of Theorem 5.2, Corollary 5.3, Propositions 6.3 and 7.3 are written out -/

public section

namespace QL

open Matrix Sieve F2 Decoder

private theorem Common.QuantumCircuit.CarriesOut.pull {X X' : Type} {Y : X → Type} [∀ x, Enc (Y x)]
    {input : X → List Bool} {R : ∀ x, Trial (Y x)} {G : Type} [Gates G] [Gates.Matrices G] {C : Common.QuantumCircuit G}
    {output} (h : C.CarriesOut input R output) {φ : X' → X}
    (inj : φ.Injective) : C.CarriesOut (fun x => input (φ x)) (fun x => R (φ x)) fun x => output (φ x) :=
  have ⟨wf, fits, _, compiles, out, erased⟩ := h
  ⟨wf, fun _ => fits _, _, compiles.pull_measuring inj, fun _ => out _,
    (erased.sole.comp (f := Sigma.map φ fun _ => id) fun _ _ _ => trivial).only⟩

namespace IntLat

variable {𝒢 : GateSet} {table : BinaryTree}

section
variable {α : Type} [Enc α] {ok : α → ℕ → Prop}

/-- The parameters are given; the size is `β`. -/
abbrev given (ok : α → ℕ → Prop) : Ctx :=
  Tape.shown (fun i : Par ok => (UnaryNumber.mk i.r, UnaryNumber.mk i.β, i.p)) Par.β

/-- The parameters have `O(β)` bits. -/
theorem short_par {ι : Type} {Γ : ι → BinaryTree} (φ : ι → Par ok) :
    PBd ⟨ι, Γ, fun i => (φ i).β⟩ fun i => leafCount (UnaryNumber.mk (φ i).r, UnaryNumber.mk (φ i).β, (φ i).p) := by
  refine (((PBd.const 8).mul .sz).add (.const 2)).of_le fun i => ?_
  change leafCount _ ≤ 8 * (φ i).β + 2
  size [(φ i).le, (φ i).bits]

theorem poly_given : PolyU (given ok) Par.r ∧ PolyU (given ok) Par.β ∧ Poly (given ok) Par.p :=
  have all : Poly (given ok) fun i => (UnaryNumber.mk i.r, UnaryNumber.mk i.β, i.p) := ⟨.inp, short_par id⟩
  ⟨all.fst, all.snd.fst, all.snd.snd⟩

/-- Circuits can be constructed from the parameters. -/
theorem fine_given : (QCtx.of (given ok)).Fine := .of poly_given.2.1 (short_par id)

/-- The parameters, and an input in `X i`. -/
abbrev reading (X : Par ok → Type) [∀ i, Enc (X i)] : QCtx := (QCtx.of (given ok)).reg X

/-- Circuits can be constructed if the inputs have at most `β` bits. -/
theorem fine_reading {X : Par ok → Type} [∀ i, Enc (X i)] (small : ∀ i (x : X i), leafCount x ≤ i.β) :
    (reading X).Fine :=
  fine_given.ext (.of_le poly_given.2.1.bd fun i x _ => small i x)

section
variable [Extra] [Extra.In 𝒢] (words : 𝒢.Worded table) {ι : Type} {r β : ι → ℕ} {p : ι → α} (one : ∀ i, 1 ≤ β i)
  (short : PBd (Tape.bare β) fun i => leafCount (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) {X Y : ι → Type}
  [∀ i, Enc (X i)] [∀ i, Enc.Injective (X i)] [∀ i, Enc (Y i)] {N W : ι → ℕ} {R : ∀ i, X i → Trial (Y i)}
include words one short

omit [Extra.In 𝒢] in
/-- ONE program writes the circuits, for the parameters that have an input. The output register consists of `w` cells
of `b ≥ m` qubits. -/
private theorem exists_uniform_cells [Sockets] [Extra.In (al := Sockets.allowed) 𝒢] {m w : ι → ℕ}
    {output : ∀ i, ℕ → Y i → List Bool} :
    let Q := (QCtx.of (Tape.shown (fun i => (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) β)).reg X
    ∀ {γ : ∀ j : Q.all.ι, Lay (R j.1 j.2.1).T} {P}, CStg Q False N W (fun _ => .unit) ⊤ γ P
      (fun j => (R j.1 j.2.1).circuit) → PBd Q.par m → Poly Q.par w → (∀ j, (γ j).w = w j.1) →
    (∀ j t b, P j t → m j.1 ≤ b → (γ j).Row b t (output j.1 b ((R j.1 j.2.1).out t))) →
    BitsOf Q.π P (fun j t s => (γ j).bits t (true, s)) (fun j => (R j.1 j.2.1).keeping.kept) → Poly Q.par N →
    (∀ i, 0 < N i) → (∀ i, W i ≤ N i) → ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i, ∃ b, m i ≤ b ∧
      UniformIn 𝒢 s.det C (r i) (β i) (p i) (N i * (β i + 2) ^ C) ((W i + 1) * (β i + 2) ^ C) (R i) (output i b)
        {w i * b} (𝒢.forward table) := by
  intro Q γ P h hm hw hγ rows tidy hN pos le
  have told : (Tape.shown (fun i : Q.occ.ι => (UnaryNumber.mk (r i.1), UnaryNumber.mk (β i.1), p i.1)) fun i =>
      β i.1).Le Q.par (·.1) :=
    .of_sz (by exact .inp) .sz
  obtain ⟨s, C, run⟩ := CStg.constructs (Q := Q) (R := fun j => R j.1 j.2.1) hN (by
    rintro ⟨i, x⟩ ⟨_, x'⟩ ⟨⟩ e
    exact congrArg _ (Subtype.ext (Enc.Injective.inj (BinaryTree.cons.inj e).2))) (fun _ => rfl) words h hm hw hγ
      rows tidy
    (told.toSub fun i => i.2) (short.via (fun i : Q.occ.ι => i.1) .sz)
  refine ⟨s, C + 1, fun i => (isEmpty_or_nonempty (X i)).elim (fun _ => ⟨_, le_rfl, fun ⟨x⟩ => isEmptyElim x⟩)
    fun ⟨x⟩ => ?_⟩
  obtain ⟨𝒞, b, ⟨among, wide, cells⟩, listed, size, space, carries⟩ := run ⟨i, ⟨i, x, trivial⟩, rfl⟩
  have more : (N i + W i + 1) * (β i + 2) ^ C ≤ N i * (β i + 2) ^ (C + 1) := by
    have : N i + W i + 1 ≤ N i * (β i + 2) := by nlinarith [pos i, one i, le i]
    exact (Nat.mul_le_mul_right _ this).trans_eq (by ring)
  have next : (β i + 2) ^ C ≤ (β i + 2) ^ (C + 1) := Nat.pow_le_pow_right (Nat.succ_pos _) C.le_succ
  exact ⟨b, wide, fun _ => ⟨𝒞, among, listed.mono (mod_cast next), cells, mod_cast size.trans more,
    space.mono (mod_cast Nat.mul_le_mul_left _ next),
    carries.pull (φ := fun y : X i => ⟨⟨i, y, trivial⟩, rfl⟩) fun _ _ e => by cases e; rfl⟩⟩

omit [Extra.In 𝒢] in
/-- The output lies in one cell; the inverses of the sockets do not occur. -/
theorem exists_uniform_among [Sockets] [Extra.In (al := Sockets.allowed) 𝒢]
    (h : CTrial ((QCtx.of (Tape.shown (fun i => (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) β)).reg X) N W
      fun j => (R j.1 j.2.1).keeping)
    (hN : Poly (Tape.shown (fun i => (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) β) N) (pos : ∀ i, 0 < N i)
    (le : ∀ i, W i ≤ N i) : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i,
      UniformIn 𝒢 s.det C (r i) (β i) (p i) (N i * (β i + 2) ^ C) ((W i + 1) * (β i + 2) ^ C) (R i)
        (among := 𝒢.forward table) := by
  obtain ⟨⟨_, hz, small⟩, -, γ, hγ, tidy, laid⟩ := h
  obtain ⟨m, hm, bound⟩ := laid.fine.ok.exists_bd ((PBd.const 2).mul hz)
  obtain ⟨s, C, uniform⟩ := exists_uniform_cells words one short (output := fun _ _ => bitsOf) laid hm (.const 1)
    (fun j => congrArg (1 + ·) (hγ j).1) (fun j t b occurs wide => .mark (hγ j).1
      ((Nat.mul_le_mul_left _ (small j _ ⟨t, occurs, rfl⟩)).trans ((bound j).trans wide)))
    (.trans (.of_index (fun _ s => (true, s)) fun _ _ _ _ => by
      simp [Lay.bits, Lay.mark, Lay.comap, Lay.prod, Lay.cell]) tidy) hN pos le
  exact ⟨s, C, fun i => (uniform i).elim fun _ h x => (h.2 x).imp
    fun _ ⟨among, listed, _, rest⟩ => ⟨among, listed, trivial, rest⟩⟩

/-- The same without sockets. -/
theorem exists_uniform_of
    (h : CTrial ((QCtx.of (Tape.shown (fun i => (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) β)).reg X) N W
      fun j => (R j.1 j.2.1).keeping)
    (hN : Poly (Tape.shown (fun i => (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) β) N) (pos : ∀ i, 0 < N i)
    (le : ∀ i, W i ≤ N i) : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i,
      UniformIn 𝒢 s.det C (r i) (β i) (p i) (N i * (β i + 2) ^ C) ((W i + 1) * (β i + 2) ^ C) (R i) :=
  have ⟨s, C, uniform⟩ := exists_uniform_among words one short h hN pos le
  ⟨s, C, fun i x => (uniform i x).imp fun _ => .imp_left fun _ => trivial⟩

omit [Extra.In 𝒢] in
/-- The output lies in a row of cells of `b` qubits, which hold the strings `cells`, followed by zeros. -/
theorem exists_uniform_row [Sockets] [Extra.In (al := Sockets.allowed) 𝒢]
    {Z : ι → Type} [∀ i, Enc (Z i)] {n : ι → ℕ} {ρ : ∀ i, Y i → ℕ → Z i}
    (h : RTrial ((QCtx.of (Tape.shown (fun i => (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) β)).reg X) N W n
      (fun j => R j.1 j.2.1) fun j => ρ j.1)
    {cells : ∀ i, Y i → List (List Bool)} (spelt : ∀ i x y, (R i x).Occurs y → (cells i y).length = n i ∧
      ∀ c < n i, ∀ k, ((cells i y).getD c []).getD k false = Lay.code (enc (ρ i y c)) k)
    (hN : Poly (Tape.shown (fun i => (UnaryNumber.mk (r i), UnaryNumber.mk (β i), p i)) β) N) (pos : ∀ i, 0 < N i)
    (le : ∀ i, W i ≤ N i) : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i, ∃ b, 0 < b ∧
      (∀ x y, (R i x).Occurs y → ∀ k < n i, 2 * leafCount (ρ i y k) ≤ b) ∧
      UniformIn 𝒢 s.det C (r i) (β i) (p i) (N i * (β i + 2) ^ C) ((W i + 1) * (β i + 2) ^ C) (R i)
        (fun y => Common.inCells b (cells i y)) {n i * b} (𝒢.forward table) := by
  obtain ⟨_, hz, small⟩ := h.small
  obtain ⟨γ, -, tidy, laid⟩ := h.keeping.laid
  obtain ⟨m, hm, bound⟩ := h.fine.ok.exists_bd ((PBd.const 2).mul hz)
  obtain ⟨s, C, uniform⟩ := exists_uniform_cells words one short
    (output := fun i b y => Common.inCells b (cells i y)) laid (hm.add (.const 1)) h.length (fun _ => rfl)
    (fun j t _ occurs _ => have ⟨length, bits⟩ := spelt _ _ _ ⟨t, occurs, rfl⟩; .inCells length bits)
    (.trans (v := fun j => (γ j).bits) (.of_index (fun _ s => (true, s)) fun _ _ _ _ => rfl) tidy) hN pos le
  refine ⟨s, C, fun i => (uniform i).imp fun b ⟨wide, written⟩ =>
    ⟨Nat.zero_lt_of_lt wide, fun x y occurs k hk => ?_, written⟩⟩
  exact (Nat.mul_le_mul_left _ (small ⟨i, x, trivial⟩ _ ⟨y, occurs, k, hk, rfl⟩)).trans
    ((bound _).trans (Nat.le_of_succ_le wide))

end

/-- `exists_uniform_of` for parameters of `O(β)` bits. -/
theorem exists_uniformIn [Extra] [Extra.In 𝒢] (words : 𝒢.Worded table)
    {X Y : Par ok → Type} [∀ i, Enc (X i)] [∀ i, Enc.Injective (X i)]
    [∀ i, Enc (Y i)] {N W : Par ok → ℕ} {R : ∀ i, X i → Trial (Y i)}
    (h : CTrial (reading X) N W fun j => (R j.1 j.2.1).keeping)
    (hN : Poly (given ok) N) (pos : ∀ i, 0 < N i) (le : ∀ i, W i ≤ N i) : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i,
      UniformIn 𝒢 s.det C i.r i.β i.p (N i * (i.β + 2) ^ C) ((W i + 1) * (i.β + 2) ^ C) (R i) :=
  exists_uniform_of words (fun i => i.one_le.trans i.le) (short_par id) h hN pos le

theorem UniformIn.uniform {X Y : Type} [Enc X] [Enc Y] {P C r β} {p : α} {T s : ℝ} {R : X → Trial Y}
    {output lengths} (h : UniformIn 𝒢 P C r β p T s R output lengths) : Uniform 𝒢 P C r β p T R output lengths :=
  fun x => (h x).imp fun _ ⟨_, listed, cells, size, _, carries⟩ => ⟨listed, cells, size, carries⟩

/-- The same without the space. -/
theorem exists_uniform [Extra] [Extra.In 𝒢] (words : 𝒢.Worded table)
    {X Y : Par ok → Type} [∀ i, Enc (X i)] [∀ i, Enc.Injective (X i)]
    [∀ i, Enc (Y i)] {N : Par ok → ℕ} {R : ∀ i, X i → Trial (Y i)}
    (h : CTrial (reading X) N N fun j => (R j.1 j.2.1).keeping)
    (hN : Poly (given ok) N) (pos : ∀ i, 0 < N i) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i, Uniform 𝒢 s.det C i.r i.β i.p (N i * (i.β + 2) ^ C) (R i) :=
  have ⟨s, C, uniform⟩ := exists_uniformIn words h hN pos fun _ => le_rfl
  ⟨s, C, fun i => (uniform i).uniform⟩

/-- The bounds may be raised. -/
theorem UniformIn.mono {X Y : Type} [Enc X] [Enc Y] {P C C' r β} {p : α} {T T' s s' : ℝ} {R : X → Trial Y}
    {output lengths among} (h : UniformIn 𝒢 P C r β p T s R output lengths among) (hC : C ≤ C') (hT : T ≤ T')
    (hs : s ≤ s') : UniformIn 𝒢 P C' r β p T' s' R output lengths among :=
  fun x => (h x).imp fun _ ⟨among, listed, cells, size, space, carries⟩ =>
    ⟨among, listed.mono (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) β]) hC), cells, size.trans hT,
      space.mono hs, carries⟩

end

variable {r β : ℕ} {R : ℚ}

private theorem isUnitList {G : Matrix (Fin r) (Fin r) ℤ} {κ l} (form : Matrix.PosDef G) (sorted : IsSorted l)
    (ok : UnitsOk G l) (le : leafCount l ≤ κ) : IsUnitList G κ l :=
  ⟨sorted.entries (by simpa using ok.length_le_card form) le, (unitsOk_iff.1 ok).1, (unitsOk_iff.1 ok).2⟩

private theorem isFullList {G : Matrix (Fin r) (Fin r) ℤ} : {l | IsFullList G l} = {l | UnitsAll G l} :=
  Set.ext fun _ => isFullList_iff

/-- The list that a circuit outputs is written in entries whose length is computed from the parameters; every length
above a polynomial bound will do. -/
private theorem exists_entries [Extra] {Q : QCtx} {N W m : Q.par.ι → ℕ} (hm : PolyU Q.par m)
    {R : ∀ j, Trial (List (Submodule ℤ (Fin (m (Q.π j)) → ℤ)))} (h : CTrial Q N W R) :
    ∃ b : Q.par.ι → ℕ, PBd Q.par b ∧ ∀ κ, PolyU Q.par κ → (∀ i, b i ≤ κ i) →
      (CTrial Q N W fun j => ((R j).map (entries (κ (Q.π j)))).keeping) ∧
        ∀ j l, (R j).Occurs l → leafCount l ≤ κ (Q.π j) := by
  obtain ⟨_, bits, small⟩ := h.small
  obtain ⟨b, bound, le⟩ := h.fine.ok.exists_bd bits
  exact ⟨b, bound, fun κ hκ le' => ⟨h.map (.latEntries (h.fine.ok.poly hm).weaken (h.fine.ok.poly hκ).weaken .var),
    fun j l occurs => (small j l occurs).trans ((le j).trans (le' _))⟩⟩

/-- Theorem 5.2, the circuit is written out. -/
theorem units_circuit (words : 𝒢.Worded table) : ∃ᵈ (s : Tape.Source) (C : ℕ), UnitsCircuit 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  let ok (R : ℚ) (β : ℕ) := 2 ≤ R ∧ leafCount R ≤ β
  obtain ⟨hr, hβ, hR⟩ := poly_given (ok := ok)
  let X (i : Par ok) := UnitsData i.r i.β i.p
  have fine := fine_reading (X := X) fun _ x => x.bits
  have input : Poly (reading X).all fun j => (j.2.1.G, j.2.1.W) := Poly.var.of_enc fun _ => rfl
  obtain ⟨_, bounded, wide⟩ := exists_entries (Q := reading X) hr (units_spec.size fine hr hβ hR input.fst
    input.snd fun j => j.2.1.input j.1.one_le j.1.le j.1.ok.1 j.1.ok.2)
  obtain ⟨e, short⟩ := bounded.exists_le
  let κ (i : Par ok) := (i.β + 2) ^ e
  obtain ⟨circuit, fits⟩ := wide κ ((hβ.un_add (.un_const 2)).un_pow e) short
  obtain ⟨s, C, uniform⟩ := exists_uniform words (X := X) (N := fun i => parN i.r i.p)
    (R := fun i x => (unitsTrial i.β i.p x.G x.W).map (entries (κ i))) (by exact circuit) (.parN hr hR)
    fun i => parN_pos i.one_le
  refine ⟨s, C + e, e, e.le_add_left C, fun r β R hr le hR bits => ?_⟩
  let i : Par ok := ⟨r, β, R, hr, le, by omega, hR, bits⟩
  have more : (β + 2 : ℝ) ^ C ≤ (β + 2) ^ (C + e) :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) β]) (C.le_add_right e)
  refine ⟨fun x => (uniform i x).imp
    fun _ ⟨listed, cells, size, carries⟩ => ⟨listed.mono more, cells, size.trans (by gcongr), carries⟩, fun x => ?_⟩
  have h := x.input hr le hR bits
  have law := units_spec.law h
  exact ⟨_, law, fun l hl => isUnitList h.form (units_spec.sorted h l hl) (units_spec.summands h l hl)
    (fits ⟨i, x, trivial⟩ l (law.mem_support.1 hl)), isFullList ▸ units_spec.complete h⟩

/-- Corollary 5.3, the circuit is written out. -/
theorem amplify_circuit (words : 𝒢.Worded table) : ∃ᵈ (s : Tape.Source) (C : ℕ), AmplifyCircuit 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  have first {R ε : ℚ} {β : ℕ} (bits : leafCount (R, ε) ≤ β) : leafCount R ≤ β := (Nat.le_add_right ..).trans bits
  let ok (p : ℚ × ℚ) (β : ℕ) := 2 ≤ p.1 ∧ leafCount p.1 ≤ β
  obtain ⟨hr, hβ, hp⟩ := poly_given (ok := ok)
  let X (i : Par ok) := UnitsData i.r i.β i.p.1
  have fine := fine_reading (X := X) fun _ x => x.bits
  have input : Poly (reading X).all fun j => (j.2.1.G, j.2.1.W) := Poly.var.of_enc fun _ => rfl
  obtain ⟨_, bounded, wide⟩ := exists_entries (Q := reading X) hr (amplify_spec.size fine hr hβ hp.fst hp.snd
    input.fst input.snd fun j => j.2.1.input j.1.one_le j.1.le j.1.ok.1 j.1.ok.2)
  obtain ⟨e, short⟩ := bounded.exists_le
  let κ (i : Par ok) := (i.β + 2) ^ e
  obtain ⟨circuit, fits⟩ := wide κ ((hβ.un_add (.un_const 2)).un_pow e) short
  obtain ⟨s, C, uniform⟩ := exists_uniform words (X := X) (N := fun i => parN i.r i.p.1)
    (R := fun i x => (amplifyTrial i.β i.p.1 i.p.2 x.G x.W).map (entries (κ i))) (by exact circuit) (.parN hr hp.fst)
    fun i => parN_pos i.one_le
  refine ⟨s, C + e, e, e.le_add_left C, fun r β R ε hr le hR pos lt bits => ?_⟩
  let i : Par ok := ⟨r, β, (R, ε), hr, le, by omega, hR, first bits⟩
  have more : (β + 2 : ℝ) ^ C ≤ (β + 2) ^ (C + e) :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) β]) (C.le_add_right e)
  refine ⟨fun x => (uniform i x).imp
    fun _ ⟨listed, cells, size, carries⟩ => ⟨listed.mono more, cells, size.trans (by gcongr), carries⟩, fun x => ?_⟩
  have h := x.input hr le hR (first bits)
  have law := amplify_spec.law (ε := ε) h
  exact ⟨_, law, fun l hl => isUnitList h.form (amplify_spec.sorted h l hl) (amplify_spec.summands h l hl)
    (fits ⟨i, x, trivial⟩ l (law.mem_support.1 hl)),
    isFullList ▸ amplify_spec.complete h pos lt⟩

/-- Proposition 6.3, the circuit is written out. -/
theorem decoder_circuit (words : 𝒢.Worded table) : ∃ᵈ (s : Tape.Source) (C : ℕ), DecoderCircuit 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  obtain ⟨hm, hβ, hε⟩ := poly_given (ok := fun (_ : ℚ) _ => True)
  let X (i : Par fun (_ : ℚ) _ => True) := DecoderData i.r i.β
  have input : Poly (reading X).all fun j => (j.2.1.G, j.2.1.W, j.2.1.t) := Poly.var.of_enc fun _ => rfl
  have circuit := decoder_spec.size (fine_reading (X := X) fun _ x => x.bits) hm hβ hε input.fst input.snd.fst
    input.snd.snd fun j => j.2.1.input j.1.one_le j.1.le
  obtain ⟨s, C, uniform⟩ := exists_uniform words (X := X) (N := fun i => parN (i.r + 1) (145 * i.r ^ 2))
    (R := fun i x => decoderTrial i.β i.p x.G x.W x.t) (by exact circuit.keeping)
    (by poly [Poly.parN]) fun _ => parN_pos (Nat.succ_pos _)
  refine ⟨s, C, fun m β ε hm le pos _ bits => ⟨uniform ⟨m, β, ε, hm, le, by omega, trivial⟩, fun x => ?_⟩⟩
  have h := x.input hm le
  exact ⟨_, decoder_spec.law h ε, fun _ => decoder_spec.sure, fun _ hz _ => decoder_spec.unique h.form hz,
    fun _ hz => PMF.pr_singleton .. ▸ decoder_spec.finds h pos hz⟩

open Sampler Regev Ket

/-- Fewer inputs. -/
private theorem _root_.QL.InputCircuit.CarriesSteps.pull [Means] {k m : ℕ}
    {F : InputCircuit (Crypto.wordBits * k * m) 𝒢.Gate}
    {X X' : Type} {input s} {A : X → Type} [∀ x, Enc (A x)] {v : ∀ x, A x} {R} (h : F.CarriesSteps input s v R)
    {φ : X' → X} (inj : φ.Injective) :
    F.CarriesSteps (fun x => input (φ x)) (fun x => s (φ x)) (fun x => v (φ x)) fun x => R (φ x) := by
  obtain ⟨_, _, _, V, z, out, _, rest, pur, ⟨short, compiles⟩, output⟩ := h
  exact ⟨_, _, _, fun x => V (φ x), z, fun x => out (φ x), _, rest, pur.comp inj,
    ⟨fun _ => short _, compiles.pull_placed inj⟩, fun _ => output _⟩

/-- The qubits of `𝒞°` are the same for all inputs. -/
private theorem _root_.QL.InputCircuit.carriesSteps_of_eq [Means] {k m : ℕ}
    {F : InputCircuit (Crypto.wordBits * k * m) 𝒢.Gate} {X I : Type} {input} {s : X → Step} {A : X → Type}
    [∀ x, Enc (A x)]
    {v : ∀ x, A x} {R : ∀ x, (s x).OnCosets} {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    [∀ i, Zero (W i)] {π : X → I} {i} (same : ∀ x, π x = i) {V : ∀ x, _ → Staged (W (π x)) (W (π x))}
    {out : ∀ x, _ → W (π x) → _} {final} {rest : BinaryTree → W i → BitVec F.qubits}
    (pur : PurifiesOn (fun x k => same x ▸ V x k) (0 : W i) (fun x k w => out x k ((same x).symm ▸ w)) R)
    (carries : F.CarriesOut input (fun x => regevOn (s x) (V x) 0 (out x) (v x)) final)
    (output : ∀ x t (u : BitVec F.a) (y : BitVec (Crypto.wordBits * k * m)), final ⟨x, t⟩ = some (u ++ y) →
      List.ofFn (registerValue y) = .ofFn t.1.2.val ∧ (u ++ y) ^^^ F.start (input x) = rest (enc t.1) (same x ▸ t.2) ∧
        (t.1.1 = 0 → t.2 = 0 → rest (enc t.1) (same x ▸ t.2) = 0#F.a ++ y)) : F.CarriesSteps input s v R := by
  obtain rfl : π = fun _ => i := funext same
  exact ⟨_, _, _, V, 0, out, final, rest, pur, carries, output⟩

/-- Cells on the trash may stand before two work cells or after them. -/
private theorem agree_cells {A B C : Type} [Enc A] [Enc B] {ρ : Lay C} (h : ρ.w = 0) :
    (Lay.cell.prod (Lay.cell.prod ρ)).Agree (ρ.prod (Lay.cell.prod Lay.cell))
      fun x : A × B × C => (x.2.2, x.1, x.2.1) := by
  refine ⟨?_, fun x k i => ?_, fun x k hk => ?_⟩ <;> dsimp only [Lay.prod, Lay.cell] at *
  · omega
  · rcases k with _ | _ | k <;> simp [h]
  · simp [show k < ρ.g by omega]

/-- The same for one work cell that holds a pair. -/
private theorem agree_cell {A B C : Type} [Enc (A × B)] {ρ : Lay C} (h : ρ.w = 0) :
    ((Lay.cell.prod ρ).comap fun x : A × B × C => ((x.1, x.2.1), x.2.2)).Agree (ρ.prod Lay.cell)
      fun x => (x.2.2, x.1, x.2.1) := by
  refine ⟨?_, fun x k i => ?_, fun x k hk => ?_⟩ <;> dsimp only [Lay.prod, Lay.cell, Lay.comap] at *
  · omega
  · cases k <;> simp [h]
  · simp [show k < ρ.g by omega]

/-- The trash of `Lay.raw` is blank at the value zero. -/
private theorem blank_raw (n b k i : ℕ) : (Lay.raw n b).trash 0 k i = false := by simp [Lay.raw]

/-- After Construction B.1, last clause, for every uniform circuit `𝒞` (`Family.Polys.exists_laid`): the whole circuit
over the gates `𝒢` is computed gate by gate. Between the NOT gates that write the input it depends on the parameters
only. -/
theorem exists_gates [Extra] [Extra.In 𝒢] (words : 𝒢.Worded table) {Q : QCtx} {F : Family Q}
    {N κ : Q.par.ι → ℕ} {R} {X A : Q.all.ι → Type} [∀ j, Enc (X j)] [∀ j, Enc (A j)] {x : ∀ j, X j}
    {n b : Q.par.ι → ℕ} {V : ∀ j, _ → Staged (Work (n (Q.π j)) (b (Q.π j))) _} {out} (h : F.Polys) (hN : Poly Q.par N)
    (pur : Q.Purified (W := fun i => Work (n i) (b i)) V out R) (laid : F.Laid N V out x)
    (hQ : Q.Fine) (apart : ∀ j j', Q.π j = Q.π j' → Q.all.inp j = Q.all.inp j' → j = j')
    {v : ∀ j, A j} (hv : Poly Q.all v) (part : PartOf x v) (hκ : PolyU Q.par κ) (pos : ∀ i, 1 ≤ κ i)
    (fits : ∀ i (y : Words (F.size i).m (F.size i).outWidth) k, |y.val k| < 2 ^ (64 * κ i - 1)) :
    ∃ (C : ∀ i : Q.occ.ι, InputCircuit (Crypto.wordBits * κ i * (F.size i).m) 𝒢.Gate) (p : Q.all.ι → ℕ), PBd Q.all p ∧
      (Poly Q.occ fun i => (C i).frame) ∧ (Streams Q.occ fun i => (C i).core) ∧
      (∀ i : Q.occ.ι, (C i).CarriesSteps (fun j : Q.Over i => (Q.all.inp j).prefixCode) (F.step ·) (v ·) (R ·)) ∧
      let U j := (C (Q.at j)).gates (Q.all.inp j).prefixCode
      (Lng Q.all (fun _ => []) (fun j => N (Q.π j)) (fun _ => ⊤) fun j => ((C (Q.at j)).a, U j)) ∧
      ∀ j, (U j).length ≤ (N (Q.π j) + 1) * p j ∧ (C (Q.at j)).qubits ≤ (N (Q.π j) + 1) * p j ∧
        ∀ ε, (F.step j).Within (fun t => (V j t).mat) (out j) ε → Prepares (U j) (F.step j).law.real ε := by
  have hb := laid.1
  obtain ⟨e, _, factor, bound, op⟩ := h.exists_regevOn hQ laid hv part
  have zero : Poly Q.par fun i => (0 : Bits (b i)) := .pi_zero (.fin hb) (.const 0)
  have beside := (LOpX.join hQ (h.regs hQ.ok) (.bits (hQ.ok.pbd hb.bd))).under
    (γ := fun j => .raw (n (Q.π j)) (b (Q.π j))) fun _ => rfl
  have fitted := (beside.fit (p := 0) (Z := fun _ => 0) (H := fun _ => 0) (N := N) (S := fun _ => ⊤) (fun _ => le_rfl)
    (fun _ => le_top) op.win fun _ => (bound _).1).congr fun _ => one_kronecker_one
  have joined := fitted.restrict (γ := fun j => Lay.cell.prod (Lay.cell.prod (.raw (n (Q.π j)) (b (Q.π j)))))
    (γ' := fun j => (Lay.cell.prod (.raw (n (Q.π j)) (b (Q.π j)))).comap
      fun x : (F.step j).Regs × Work (n (Q.π j)) (b (Q.π j)) => ((x.1, x.2.1), x.2.2))
    (fun _ x => (x.2.2, x.1, x.2.1)) (fun _ _ _ e => congrArg (fun y => (y.2.1, y.2.2, y.1)) e)
    (fun _ => agree_cells rfl) (fun _ => agree_cell rfl) (fun _ => by exact (bound _).1)
    fun _ => one_le_two.trans (bound _).1
  obtain ⟨C, p, hp, ha, core, carries, gates, H⟩ := LStg.exists_written words
    (A := fun i => (F.size i).Regs × Work (n i) (b i)) (fun _ => (Equiv.prodAssoc ..).symm)
    (op.after (.move joined)) hN factor (bound · |>.2) apart
    (h.toPolys.regs.prod (QCtx.Reg.bits (Q := .of Q.par) hb.bd)) (fun _ => Lay.inj_raw _ _)
    (z₀ := fun _ => 0) (fun _ _ _ => ⟨rfl, blank_raw ..⟩) h.m hκ (final := fun _ y => ((0, y), 0))
    (read := fun _ x => x.1.2) (val := fun _ => Words.val) (back := fun _ => Lwe.residueOf _) Poly.var.fst.snd.words_val
    ((h.zero.fst.weaken.mk (((Poly.const 2).nat_pow h.outWidth).weaken.red .var)).mk zero.weaken) (fun _ _ => rfl)
    (fun _ y => funext fun j => ZMod.coe_valMinAbs _) pos fits
  have occ : Q.all.Le Q.occ Q.at := hQ.ok.up.toSub _
  refine ⟨C, fun j => p (Q.at j), hp.le occ, ha, core, fun i => ?_, (Lng.small (ha.fst.le occ)).mk gates,
    fun j => ⟨(H j).1, (H j).2.1, fun _ near => (H j).2.2 _ _ ?_⟩⟩
  · obtain ⟨final, rest, carries, output⟩ := carries i
    refine InputCircuit.carriesSteps_of_eq (W := fun i => Work (n i) (b i)) (fun j : Q.Over i => j.2)
      (rest := fun code w => Function.extend enc (fun r : (F.size i).Regs => rest (r, w)) 0 code) (pur i) carries
      fun ⟨j, over⟩ t x y placed => ?_
    obtain rfl : Q.at j = i := Subtype.ext over
    obtain ⟨value, erased, blank⟩ := output _ t x y placed
    have coded := (Enc.Injective.inj (α := (F.size (Q.π j)).Regs)).extend_apply (fun r => rest (r, t.2)) 0 t.1
    refine ⟨value, erased.trans coded.symm, fun registers work => coded.trans (blank ?_)⟩
    exact congrArg _ (show t = ((0, t.1.2), 0) from Prod.ext (Prod.ext registers rfl) work)
  exact (congrArg (gap _ _ · _) (Step.mat_regevOn (v j))).trans_le near.state

/-! ### The data are the input, their sizes are the parameters -/

variable {E : Type} [Enc E] {range : Pars E → Prop}

private theorem roundsAt_le {a : ℕ × ℕ} {β : ℕ} (long : 14 ≤ β) :
    Machine.roundsAt a β ≤ (β + 2) ^ (a.1 / 4 + 1 + a.2) := by
  have constant : 2 ^ a.1 ≤ (2 ^ 4) ^ (a.1 / 4 + 1) := pow_mul 2 .. ▸ Nat.pow_le_pow_right two_pos (by omega)
  rw [Machine.roundsAt, pow_add _ _ a.2]
  exact Nat.mul_le_mul_right _ (constant.trans (Nat.pow_le_pow_left (by omega) _))

/-- The unitary circuits of Construction B.1 with the registers `s m β ε` belong to a family for all parameters. ONE
program lists them. -/
theorem exists_family [Extra] [Extra.In 𝒢] (words : 𝒢.Worded table) {X : {i // range i} → Type} [∀ i, Enc (X i)]
    [∀ i, Enc.Injective (X i)] (given : Bounded X) {s : ℕ → ℕ → ℚ → Size} {gram c N R}
    {Y : (bounded range X).all.ι → Type} [∀ j, Enc (Y j)] {y : ∀ j, Y j}
    (h : Family.Samples (Q := bounded range X) ⟨fun i => s i.1.r i.1.β i.1.p.2, gram, c⟩ N R y)
    {A : (bounded range X).all.ι → Type} [∀ j, Enc (A j)] {v : ∀ j, A j} (hv : Poly (bounded range X).all v)
    (part : PartOf y v) (long : ∀ j : (bounded range X).all.ι, 14 ≤ j.1.1.β) :
    ∃ᵈ (L : Tape.Source) (C : ℕ), ∃ (F : SamplerFamily 𝒢 E s) (p : (bounded range X).all.ι → ℕ),
      let 𝒞 (j : (bounded range X).all.ι) := F j.1.1.r j.1.1.β j.1.1.p
      let U j := (𝒞 j).gates (bitsOf ((UnaryNumber.mk j.1.1.r, UnaryNumber.mk j.1.1.β, j.1.1.p), j.2.1))
      PBd (bounded range X).all p ∧
      (Lng (bounded range X).all (fun _ => []) (fun j => N j.1) (fun _ => ⊤) fun j => ((𝒞 j).a, U j)) ∧
      ∀ j, let step : Step := ⟨_, gram j, c j⟩
        (𝒞 j).IsUniform L.det (UnaryNumber.mk j.1.1.r, UnaryNumber.mk j.1.1.β, j.1.1.p) ((j.1.1.β + 2) ^ C) ∧
        (U j).length ≤ (N j.1 + 1) * p j ∧ (𝒞 j).qubits ≤ (N j.1 + 1) * p j ∧
        (𝒞 j).CarriesSteps (fun x : X j.1 => bitsOf ((UnaryNumber.mk j.1.1.r, UnaryNumber.mk j.1.1.β, j.1.1.p), x))
          (fun x => ⟨_, gram ⟨j.1, x, trivial⟩, c ⟨j.1, x, trivial⟩⟩) (fun x => v ⟨j.1, x, trivial⟩)
          (fun x => R ⟨j.1, x, trivial⟩) ∧ Prepares (U j) step.law.real step.ε := by
  classical
  have wide (z : Size) : 1 ≤ z.outWidth := by unfold Size.outWidth; omega
  have room (z : Size) : z.outWidth < 64 * z.outWidth - 1 := by have := wide z; omega
  obtain ⟨_, _, _, _, pur, laid, near⟩ := h.laid
  obtain ⟨𝒞, p, hp, qubits, core, carries, gates, H⟩ := exists_gates words h.polys h.size pur laid given.fine
    (by rintro ⟨i, x⟩ ⟨_, x'⟩ ⟨⟩ e; exact congrArg _ (Subtype.ext (Enc.Injective.inj (BinaryTree.cons.inj e).2)))
    hv part h.polys.outWidth (fun _ => wide _)
    fun _ y j => (y.abs_val_le j).trans_lt (pow_lt_pow_right₀ one_lt_two (room _))
  have few := given.fine.short.weakenSub (R := (· ∈ Set.range (bounded range X).π))
  have coded : Streams (bounded range X).occ fun i => (𝒞 i).core.map enc :=
    core.of_enc fun _ => by rw [List.map_map]; rfl
  let Γ := Tape.shown (fun i : (bounded range X).occ.ι => (UnaryNumber.mk i.1.1.r, UnaryNumber.mk i.1.1.β, i.1.1.p))
    (·.1.1.β)
  have shown : Poly Γ fun i => (UnaryNumber.mk i.1.1.r, UnaryNumber.mk i.1.1.β, i.1.1.p) :=
    ⟨.inp, short_par fun i : Γ.ι => i.1.1⟩
  have told : Γ.Le (bounded range X).occ _root_.id := (le_bounded shown.fst shown.snd.fst shown.snd.snd).toSub (·.2)
  obtain ⟨L, a, lists⟩ := Streams.exists_lists
    ((coded.cons few (qubits.of_enc (b := fun i => enc (𝒞 i).frame) fun _ => rfl)).le told)
    (short_par fun i : Γ.ι => i.1.1)
  let F : SamplerFamily 𝒢 E s := fun r β p =>
    if occurs : ∃ one le bits, ∃ h : range ⟨r, β, p, one, le, bits, trivial⟩, Nonempty (X ⟨_, h⟩) then
      𝒞 ⟨⟨_, occurs.2.2.2.1⟩, occurs.2.2.2.2.elim fun x => ⟨⟨_, x, trivial⟩, rfl⟩⟩
    else ⟨0, 0, .ofIsEmpty, nofun, nofun, [], nofun⟩
  have family j : F j.1.1.r j.1.1.β j.1.1.p = 𝒞 ((bounded range X).at j) :=
    dite_eq_left ⟨j.1.1.one_le, j.1.1.le, j.1.1.bits, j.1.2, ⟨j.2.1⟩⟩
  refine ⟨L, a.1 / 4 + 1 + a.2, F, p, ?_⟩
  intro member _
  have same : member = fun j => 𝒞 ((bounded range X).at j) := funext family
  clear_value member
  subst same
  refine ⟨hp, gates, fun j => ⟨?_, (H j).1, (H j).2.1,
    (carries _).pull (φ := fun x : X j.1 => ⟨⟨j.1, x, trivial⟩, rfl⟩) fun _ _ same => by cases same; rfl,
    (H j).2.2 _ (near j)⟩⟩
  have listed := lists ((bounded range X).at j)
  rw [List.map_cons, List.map_map] at listed
  exact listed.mono (mod_cast roundsAt_le (long j))

/-- ONE program writes the circuit of Construction B.1 from the data. -/
theorem exists_writesSampler {ok : E → Draw → Prop} [Extra] [Extra.In 𝒢] (words : 𝒢.Worded table)
    {R N} (h : DrawFamily range ok R N) (pos : ∀ i, 0 < N i)
    (valid : ∀ j : (boundedDraws range ok).all.ι, (drawAt j).Valid) :
    ∃ᵈ (s : Tape.Source) (L : Tape.Source) (C : ℕ), ∃ F, ∀ j : (boundedDraws range ok).all.ι,
      WritesSampler 𝒢 s.det C L.det F (ok j.1.1.p.1) (R j.1.1.p.1) (drawAt j) j.1.1.β j.1.1.p.1
        (N j.1 * (j.1.1.β + 2) ^ C) := by
  have data := poly_drawAt range ok
  obtain ⟨L, c', F, p, hp, gates, H⟩ := exists_family words (bounded_draws range ok) (s := drawSize) h
    (data.fst.mk data.snd.snd.fst) id fun j => ((drawAt j).le_leafCount j.1.1.one_le).trans j.2.1.2.2
  let β (j : (boundedDraws range ok).all.ι) := j.1.1.β
  let v (j : (boundedDraws range ok).all.ι) :=
    ((UnaryNumber.mk j.1.1.r, UnaryNumber.mk (β j), j.1.1.p), (drawAt j).data)
  have few : PBd (Tape.bare β) fun j => leafCount (v j) :=
    (short_par fun j : (boundedDraws range ok).all.ι => j.1.1).add
    (PBd.sz.of_le fun j => (drawAt j).leafCount_data_le.1.trans j.2.1.2.2)
  let Γ := Tape.shown v β
  have shown : Poly Γ v := ⟨.inp, few.via _root_.id .sz⟩
  have pars := le_bounded (par := fun j : Γ.ι => j.1) shown.fst.fst shown.fst.snd.fst shown.fst.snd.snd
  have input : Poly Γ fun j => j.2.1 := shown.snd.of_enc fun _ => rfl
  have told : Γ.Le (boundedDraws range ok).all _root_.id := pars.cut input fun _ => trivial
  obtain ⟨s, c, run⟩ := ((gates.le told).of_shown few).exists_dtime_fit (.of_bd few)
  obtain ⟨d, hd⟩ := (hp.le told).exists_le
  refine ⟨s, L, max (max c d) c' + 1, F, fun j => ?_⟩
  have more {l} (le : l ≤ max c d) :
      (((N j.1 + 1) * (β j + 2) ^ l : ℕ) : ℝ) ≤ N j.1 * (β j + 2) ^ (max (max c d) c' + 1) := by
    have double : N j.1 + 1 ≤ N j.1 * (β j + 2) := by nlinarith [pos j.1]
    rw [pow_succ', ← mul_assoc]
    exact mod_cast Nat.mul_le_mul double (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_of_le_left le))
  obtain ⟨listed, len, qubits, carries, prepares⟩ := H j
  have law : (fun y => drawProb (drawAt j) {y}) = (drawAt j).law.real :=
    funext fun y => (pr_law (valid j).posDef (valid j).sSq_pos _).symm.trans (PMF.pr_singleton ..)
  exact ⟨(run j).mono (more (le_max_left ..)) (more (le_max_left ..)) fun _ => _root_.id,
    le_trans (mod_cast len.trans (Nat.mul_le_mul_left _ (hd j))) (more (le_max_right ..)),
    le_trans (mod_cast qubits.trans (Nat.mul_le_mul_left _ (hd j))) (more (le_max_right ..)), carries,
    law ▸ prepares, Common.InTurn.mono listed
      (pow_le_pow_right₀ (by linarith [(β j).cast_nonneg (α := ℝ)]) ((le_max_right ..).trans (Nat.le_succ _)))⟩

/-- Proposition 7.3, the circuit is written out. -/
theorem samples_circuit (words : 𝒢.Worded table) :
    ∃ᵈ (s : Tape.Source) (L : Tape.Source) (C : ℕ), SamplesCircuit 𝒢 s.det C L.det := by
  let := 𝒢.extra
  have := words.had
  obtain ⟨s, L, C, F, written⟩ :=
    exists_writesSampler words samples_family (fun _ => parN_pos (Nat.succ_pos _)) valid_allDraws
  exact ⟨s, L, C, F, fun q β hm ok bits =>
    written ⟨⟨q.pars hm bits (q.unit_short bits), trivial⟩, ⟨q.data, ok, bits⟩, trivial⟩⟩

/-- The program writes, from the data `q` alone, the number of words of an integer, the number of further qubits and the
gates of a circuit that prepares the superposition of the samples; `T` bounds the steps, the gates and the qubits. -/
@[expose] def WritesFromData (𝒢 : GateSet) (P : Crypto.Prog Empty Empty) (q : Draw) (width : ℕ) (T : ℝ) : Prop :=
  ∃ (words further : ℕ) (U : List (Placed (further + Crypto.wordBits * words * q.m) 𝒢.Gate)),
    DeterministicTime P q T (· = (words, further, U)) ∧ words ≤ width ∧ U.length ≤ T ∧
      (further + Crypto.wordBits * words * q.m : ℕ) ≤ T ∧ Prepares U (fun y => drawProb q {y}) q.ε

theorem WritesFromData.mono {P q} {width width' : ℕ} {T T' : ℝ} (h : WritesFromData 𝒢 P q width T)
    (wider : width ≤ width') (more : T ≤ T') : WritesFromData 𝒢 P q width' T' :=
  have ⟨_, _, _, run, short, gates, qubits, prepares⟩ := h
  ⟨_, _, _, run.mono more more fun _ => _root_.id, short.trans wider, gates.trans more, qubits.trans more, prepares⟩

/-- The same circuits for the parameters that the data determine: `β` is their bit length, and the further parameters
`k q` are computed. -/
theorem exists_writesFromData {ok : E → Draw → Prop} [Extra] [Extra.In 𝒢] (words : 𝒢.Worded table)
    {R N} (h : DrawFamily range ok R N) (pos : ∀ i, 0 < N i)
    (valid : ∀ j : (boundedDraws range ok).all.ι, (drawAt j).Valid) {k : Draw → E} (hk : Poly draws fun q => k q.1)
    (short : ∀ q, leafCount (k q) ≤ 5 * leafCount q)
    (within : ∀ q : draws.ι, range (q.1.pars q.2.pos le_rfl (short q.1))) (self : ∀ q, q.Valid → ok (k q) q) :
    ∃ (s : Tape.Source) (C : ℕ), ∀ q : draws.ι,
      WritesFromData 𝒢 s.det q.1 ((leafCount q.1 + 2) ^ C) (N ⟨_, within q⟩ * (leafCount q.1 + 2) ^ C) := by
  have data := poly_drawAt range ok
  obtain ⟨_, _, F, p, hp, gates, H⟩ := exists_family words (bounded_draws range ok) (s := drawSize) h
    (data.fst.mk data.snd.snd.fst) id fun j => ((drawAt j).le_leafCount j.1.1.one_le).trans j.2.1.2.2
  let j (q : draws.ι) : (boundedDraws range ok).all.ι := ⟨⟨_, within q⟩, ⟨q.1.data, self _ q.2, le_rfl⟩, trivial⟩
  let β (q : draws.ι) := leafCount q.1
  let Γ := Tape.shown (fun q : draws.ι => q.1) β
  have query : Poly Γ fun q => q.1 := ⟨.inp, .sz⟩
  have rank := Draw.polyU_m query
  have further := hk.le (le_draws query (·.2) rank.bd)
  have pars : Γ.Le (boundedDraws range ok).par fun q => (j q).1 :=
    le_bounded rank query.un_leafCount (further.mk (Draw.poly_ε query))
  have input : Poly Γ fun q => (j q).2.1 := (Draw.poly_data query).of_enc fun _ => rfl
  have told : Γ.Le (boundedDraws range ok).all j := pars.cut input fun _ => trivial
  have width := (polys_drawSize rank query.un_leafCount (Draw.poly_ε query)).outWidth
  obtain ⟨s, c, run⟩ := (((Lng.small width.toPoly).mk (gates.le told)).of_shown .sz).exists_dtime_fit (.of_bd .sz)
  obtain ⟨d, hd⟩ := (hp.le told).exists_le
  obtain ⟨e, he⟩ := width.bd.exists_le
  refine ⟨s, max (max c d) e + 1, fun q => ?_⟩
  have more {l} (le : l ≤ max c d) :
      (((N (j q).1 + 1) * (β q + 2) ^ l : ℕ) : ℝ) ≤ N (j q).1 * (β q + 2) ^ (max (max c d) e + 1) := by
    have double : N (j q).1 + 1 ≤ N (j q).1 * (β q + 2) := by nlinarith [pos (j q).1]
    rw [pow_succ', ← mul_assoc]
    exact mod_cast Nat.mul_le_mul double (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_of_le_left le))
  obtain ⟨-, len, qubits, -, prepares⟩ := H (j q)
  have law : (fun y => drawProb (drawAt (j q)) {y}) = (drawAt (j q)).law.real :=
    funext fun y => (pr_law (valid (j q)).posDef (valid (j q)).sSq_pos _).symm.trans (PMF.pr_singleton ..)
  exact ⟨_, _, _, (run q).mono (more (le_max_left ..)) (more (le_max_left ..)) fun _ => _root_.id,
    (he q).trans (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_right ..).trans (Nat.le_succ _))),
    le_trans (mod_cast len.trans (Nat.mul_le_mul_left _ (hd q))) (more (le_max_right ..)),
    le_trans (mod_cast qubits.trans (Nat.mul_le_mul_left _ (hd q))) (more (le_max_right ..)), law ▸ prepares⟩

/-- Proposition 7.3, the circuit is written from the data alone. -/
theorem samples_fromData (words : 𝒢.Worded table) : ∃ (s : Tape.Source) (C : ℕ), ∀ q : Draw, 1 ≤ q.m → IsDraw q →
    WritesFromData 𝒢 s.det q ((leafCount q + 2) ^ C) (parN (q.m + 1) (145 * q.m ^ 2) * (leafCount q + 2) ^ C) := by
  let := 𝒢.extra
  have := words.had
  obtain ⟨s, C, written⟩ := exists_writesFromData words samples_family (fun _ => parN_pos (Nat.succ_pos _))
    valid_allDraws (k := fun _ => ()) (.const ()) (·.unit_short le_rfl) (fun _ => trivial) fun _ v => v.isDraw
  exact ⟨s, C, fun q hm ok => written ⟨q, ok.valid hm⟩⟩

end IntLat

end QL
