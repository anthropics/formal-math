/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Circuits.Groups
public import QL.Close.Long.Basic
public import QL.Quantum.GateSets.Wording
import QL.P01.Four.Groups.Circuit
import QL.P01.Written.Chained
import QL.Quantum.Texts.Gates.Listed
import QL.P01.Adjoint.Decomposition.Split
import QL.P01.Ball.Written
import QL.Quantum.Staged.Long.Nested
import QL.Poly.Tactic.Reuse.Unpack
import QL.Witness.Inputs
import QL.P01.Adjoint.Decomposition.Long
public import QL.Quantum.Mixed

/-! # Corollary 36.5 for a given uniform circuit -/

namespace QL

open IntLat Common
open scoped Pointwise

namespace Pair

public theorem pairwise_sortedImages {ι : Type} [Fintype ι] [Enumeration ι] [Enc ι] (L : Submodule ℤ (ι → ℚ))
    (l : List (Matrix ι ι ℚ)) : ((sortedImages L l).map hermiteBasis).Pairwise (bitsOf · ≤ bitsOf ·) := by
  have sorted : (sortedImages L l).Pairwise fun P P' => (enc P).prefixCode ≤ (enc P').prefixCode :=
    List.pairwise_insertionSort encLe _
  refine List.pairwise_map.2 (sorted.imp fun {P P'} le => not_lt.1 fun lt => le.not_gt ?_)
  exact List.Lex.cons (List.Lex.append_left _ lt (enc (0 : ι → ℚ)).prefixCode)

/-- PAPER. Construction 36.4: the list of the Hermite normal forms is sorted in the sense of Convention A.9, in every
register that holds it. -/
public theorem sortedIn_sortedImages {ι : Type} [Fintype ι] [Enumeration ι] [Enc ι] [Enc.Injective ι] {n κ : ℕ}
    (L : Submodule ℤ (ι → ℚ)) (l : List (Matrix ι ι ℚ))
    (fits : FitsIn n κ ((sortedImages L l).map hermiteBasis)) :
    SortedIn n κ ((sortedImages L l).map hermiteBasis) :=
  sortedIn (pairwise_sortedImages L l) fits

variable {𝒢 : GateSet}

variable (𝒢) in
/-- The data of the statement. -/
derive_inputs Told of (SplittingOver 𝒢 _ _) at UniformList named gen omitting s

namespace Told

variable (i : Told 𝒢)

private abbrev Data : Type := GenData i.I i.r i.β i.p i.ok

private abbrev told :
    UnaryNumber × UnaryNumber × (ProgramTable.Table × ℕ) × BinaryTree × ℕ × UnaryNumber × UnaryNumber :=
  (⟨i.r⟩, ⟨i.T⟩, i.d, i.q, i.n, ⟨i.𝒞.inputQubits⟩, ⟨i.b⟩)

/-- The entry and the state in what a round reads. -/
private noncomputable abbrev entry (u : List Bool) : Matrix i.I.T i.I.T ℚ :=
  (Common.reading ((u.drop i.𝒞.inputQubits).take i.b)).getD 1

@[inherit_doc entry]
private noncomputable abbrev state (u : List Bool) : Matrix i.I.T i.I.T ℚ × List (Matrix i.I.T i.I.T ℚ) :=
  (Common.reading (true :: u.drop (i.𝒞.inputQubits + i.b))).getD (0, [])

variable {i}

private theorem Data.valid (x : i.Data) : (x.1.query i.p).ValidSplit := i.gen.valid _ x.2.2

private theorem Data.fits (x : i.Data) : (bitsOf x).length ≤ i.𝒞.inputQubits := (i.gen.returns x).1

private abbrev Reached (x : i.Data) : Matrix i.I.T i.I.T ℚ × List (Matrix i.I.T i.I.T ℚ) → Prop :=
  SplitState x.1.S (x.1.query i.p).L (x.1.query i.p).N (endStr x.1.Ω)

private abbrev Sound (x : i.Data) (l : List (Matrix i.I.T i.I.T ℚ)) : Prop :=
  AllIn l (OrthQ x.1.S (x.1.query i.p).L (endStr x.1.Ω)
    ((2 : ℤ) • rr (x.1.query i.p).L (x.1.query i.p).N (endStr x.1.Ω)))

private theorem Sound.reached {x : i.Data} {l} (sound : Sound x l) (k : ℕ) :
    Reached x ((l.take k).foldl splitRound (0, [])) := ⟨_, fun h mem => sound h (List.mem_of_mem_take mem), rfl⟩

private noncomputable abbrev result (x : i.Data) (s : Matrix i.I.T i.I.T ℚ × List (Matrix i.I.T i.I.T ℚ)) :
    List (List (i.I.T → ℚ)) := (sortedImages (x.1.query i.p).L s.2).map hermiteBasis

/-- The result in `r` entries of `κ` bits. -/
private abbrev output (i : Told 𝒢) (κ : ℕ) (l : List (List (i.I.T → ℚ))) : List Bool := inCells κ (slots i.r l)

/-- The states and the results have fewer than `κ` bits. -/
private def Short (i : Told 𝒢) (κ : ℕ) : Prop :=
  ∀ (x : i.Data) s, Reached x s → (bitsOf s).length < κ ∧ (bitsOf (result x s)).length < κ

private theorem Short.fitsIn {κ : ℕ} (short : i.Short κ) {x : i.Data} {s} (reached : Reached x s) :
    FitsIn i.r κ (result x s) := by
  refine ⟨?_, fun a mem => ?_⟩
  · simpa [sortedImages, x.valid.toValid.frame.card] using (reached.mem x.valid.pair x.valid.single).2.1
  · have := leafCount_le_of_mem mem
    have := length_bitsOf a
    have := length_bitsOf (result x s)
    have := (short x s reached).2
    omega

/-- On the input, an entry and a state in `r κ + κ` places the programs write the result and the next state. -/
private def Answers (i : Told 𝒢) (κ t : ℕ) (round last : BinaryTree) : Prop :=
  ∀ (x : i.Data) u, u.length = i.𝒞.inputQubits + i.b + (i.r * κ + κ) → bitsOf x <+: u → Reached x (i.state u) →
    answer last t u = i.output κ (result x (i.state u)) ++ bitsOf (result x (i.state u)) ∧
      (Sound x [i.entry u] → answer round t u = bitsOf (splitRound (i.state u) (i.entry u)))

end Told

private abbrev told (𝒢 : GateSet) : Ctx := Tape.shown (Told.told (𝒢 := 𝒢)) (·.T)

private theorem short : PBd (Tape.bare (Told.T (𝒢 := 𝒢))) fun i => leafCount i.told := by
  refine (((PBd.const 5).mul .sz).add (.const 5)).of_le fun i => ?_
  obtain ⟨bits, _, _, _⟩ := i.gen.short
  change leafCount i.told ≤ 5 * i.T + 5
  simp only [leafCount_pair, leafCount_un_mk] at bits ⊢
  omega

private theorem poly_data_told : Poly (told 𝒢) Told.told := ⟨.inp, short.via id .sz⟩

private theorem poly_data {Δ : Ctx} {φ : Δ.ι → Told 𝒢} {x : ∀ j, (φ j).Data} (hx : Poly Δ x) :
    Poly Δ (fun j => (x j).1.S) ∧ PBd Δ (fun j => leafCount ((x j).1.query (φ j).p).L) ∧ Poly Δ fun j => (x j).1.b :=
  have input : Poly Δ fun j => (x j).1 := hx.of_enc fun _ => rfl
  have data := GenInput.poly_data input
  ⟨data.fst, (GenInput.poly_lattices input fun j => (x j).valid.toValid).1.leafCount, data.snd.fst⟩

/-- The length of the states and of the result. -/
private theorem exists_length : ∃ κ : Told 𝒢 → ℕ, PolyU (told 𝒢) κ ∧ ∀ i, 0 < κ i ∧ i.Short (κ i) := by
  have all := poly_data_told (𝒢 := 𝒢)
  unpack all with _ hT _ _ _ ha _
  have inputs : Small (told 𝒢) Told.Data ⊤ := .of_le (ha.bd.add (.const 1)) fun i x _ => by
    have := length_bitsOf x
    have := x.fits
    omega
  obtain ⟨hS, hL, hb⟩ := poly_data (Δ := (told 𝒢).ext Told.Data ⊤) Poly.var
  have states := small_splitState hS hL (·.2.1.valid.pair) (·.2.1.valid.single)
  have results := poly_splitResult (Γ := ((told 𝒢).ext Told.Data ⊤).ext _ fun j => Told.Reached j.2.1) hS.weaken
    hL.weaken (·.1.2.1.valid.pair) (·.1.2.1.valid.single) .var (·.2.2) hb.weaken (·.1.2.1.valid.basis)
  obtain ⟨_, bound, le₁⟩ := (Poly.var.leafCount.add results.leafCount).of_ext states
  obtain ⟨_, bound, le₂⟩ := bound.of_ext inputs
  obtain ⟨m, hm, le₃⟩ := (QCtx.Fine.of hT all.2).ok.unary _ ((PBd.const 2).mul bound)
  refine ⟨_, hm.un_succ, fun i => ⟨Nat.succ_pos _, fun x s h => ?_⟩⟩
  have := (le₁ ⟨i, x, trivial⟩ s h).trans (le₂ i x trivial)
  have := le₃ i
  have := length_bitsOf s
  have := length_bitsOf (Told.result x s)
  dsimp only [Told.result] at *
  omega

/-- The two programs. -/
private theorem exists_programs {κ : Told 𝒢 → ℕ} (hκ : PolyU (told 𝒢) κ) :
    ∃ (t : Told 𝒢 → ℕ) (round last : Told 𝒢 → BinaryTree), PolyU (told 𝒢) t ∧ Poly (told 𝒢) round ∧ Poly (told 𝒢) last ∧
      ∀ i : Told 𝒢, i.Answers (κ i) (t i) (round i) (last i) := by
  have all := poly_data_told (𝒢 := 𝒢)
  unpack all with rank hT _ _ _ ha hb
  have ok := (QCtx.Fine.of hT all.2).ok
  let m (i : Told 𝒢) := i.r * κ i + κ i
  have hm : PolyU (told 𝒢) m := (rank.un_mul hκ).un_add hκ
  have programs (more : ∀ i : Told 𝒢, i.Data → List Bool → Prop) (y : ∀ i : Told 𝒢, i.Data → List Bool → List Bool)
      (hy : ∀ {Δ : Ctx} {φ : Δ.ι → Told 𝒢} {x : ∀ j, (φ j).Data} {u : Δ.ι → List Bool}, Poly Δ x →
        PolyU Δ (fun j => (φ j).r) → PolyU Δ (fun j => κ (φ j)) → Poly Δ (fun j => (φ j).entry (u j)) →
        Poly Δ (fun j => (φ j).state (u j)) → (∀ j, Told.Reached (x j) ((φ j).state (u j)) ∧ more _ (x j) (u j)) →
        Poly Δ fun j => y _ (x j) (u j)) :
      ∃ (c : Told 𝒢 → BinaryTree) (t : Told 𝒢 → ℕ), Poly (told 𝒢) c ∧ PolyU (told 𝒢) t ∧ ∀ i (x : i.Data) u,
        u.length = i.𝒞.inputQubits + i.b + m i → bitsOf x <+: u → Told.Reached x (i.state u) → more i x u →
        ∀ t' ≥ t i, answer (c i) t' u = y i x u := by
    let P (i : Told 𝒢) (u : List Bool) := u.length = i.𝒞.inputQubits + i.b + m i ∧
      ∃ x : i.Data, bitsOf x <+: u ∧ Told.Reached x (i.state u) ∧ more i x u
    have small : Small (told 𝒢) (fun _ => List Bool) P :=
      .of_le (((PBd.const 2).mul ((ha.bd.add hb.bd).add hm.bd)).add (.const 1)) fun i u h => h.1 ▸ leafCount_bits_le u
    have read : Poly ((told 𝒢).ext _ P) fun j => j.2.2.2.choose :=
      ((Poly.reading (γ := fun _ => BinaryTree) .var ((Poly.const true).cons .var)).option_getD (.const .nil)).of_enc
        fun j => by
          have begins : bitsOf (enc j.2.2.2.choose) <+: j.2.1 := j.2.2.2.choose_spec.1
          rw [reading_eq_some.2 ((List.prefix_cons_inj _).2 begins)]
          rfl
    have hS := (poly_data read).1
    have matrices := PolyDec.matrix hS.enum_of_matrix hS.enum_of_matrix .rat
    obtain ⟨c, t, hc, ht, answers⟩ := Poly.exists_answer_with ok all.enc small (hy read rank.weaken hκ.weaken
      ((Poly.reading matrices (.list_take_un hb.weaken (.list_drop_un ha.weaken .var))).option_getD
        ((Poly.const 1).matrix_one hS.enum_of_matrix))
      ((Poly.reading (matrices.prod matrices.list) ((Poly.const true).cons
        (.list_drop_un (ha.un_add hb).weaken .var))).option_getD ((poly_zero_like hS).mk .nil))
      fun j => j.2.2.2.choose_spec.2)
    refine ⟨c, t, hc, ht, fun i x u length begins reached extra t' more => ?_⟩
    have h : P i u := ⟨length, x, begins, reached, extra⟩
    exact (answers i u h t' more).trans (congrArg (y i · u) (eq_of_bitsOf_prefix h.2.choose_spec.1 begins))
  obtain ⟨round, t, hr, ht, rounds⟩ := programs (fun i x u => Told.Sound x [i.entry u])
    (fun i _ u => bitsOf (splitRound (i.state u) (i.entry u))) fun {_ _ x _} hx _ _ entry state h =>
      (poly_splitRound (poly_data hx).1 (poly_data hx).2.1 (x · |>.valid.pair) (x · |>.valid.single) state
        (h · |>.1) entry (h · |>.2)).enc.val_prefixCode
  obtain ⟨last, t', hl, ht', lasts⟩ := programs ⊤
    (fun i x u => i.output (κ i) (Told.result x (i.state u)) ++ bitsOf (Told.result x (i.state u)))
    fun {_ _ x _} hx rank width _ state h =>
      have result := poly_splitResult (poly_data hx).1 (poly_data hx).2.1 (x · |>.valid.pair) (x · |>.valid.single)
        state (h · |>.1) (poly_data hx).2.2 (x · |>.valid.basis)
      result.share fun result =>
        (poly_inCells_slots rank.weaken width.weaken result).list_append result.enc.val_prefixCode
  exact ⟨fun i => t i + t' i, round, last, ht.un_add ht', hr, hl, fun i x u length begins reached =>
    ⟨lasts i x u length begins reached trivial _ le_add_self,
      fun sound => rounds i x u length begins reached sound _ le_self_add⟩⟩

/-- What a round reads: the input, an entry and the state. -/
private theorem Told.reads (i : Told 𝒢) (x : i.Data) {f : ℕ → Bool}
    (input : ∀ k < i.𝒞.inputQubits, f k = (bitsOf x).getD k false) {c s : List Bool} (cell : c.length = i.b) {m k : ℕ}
    {l : List (Matrix i.I.T i.I.T ℚ)}
    (shown : k = 0 ∧ s = .replicate m false ∨ bitsOf ((l.take k).foldl splitRound (0, [])) <+: s) :
    let u := (List.range i.𝒞.inputQubits).map f ++ c ++ s
    bitsOf x <+: u ∧ i.entry u = (Common.reading c).getD 1 ∧ i.state u = (l.take k).foldl splitRound (0, []) := by
  refine ⟨.trans ?_ ((List.prefix_append ..).trans (List.prefix_append ..)), ?_, ?_⟩
  · exact List.prefix_iff_getElem.2 ⟨by simpa using x.fits, fun k hk => by
      simp [input k (hk.trans_le (x.fits)), hk]⟩
  · simp [entry, ← cell]
  · rw [state, List.drop_left' (by simp [cell])]
    obtain ⟨rfl, rfl⟩ | shown := shown
    · refine congrArg (Option.getD · _) (Option.eq_none_iff_forall_ne_some.2 fun y spelt => ?_)
      simpa using ((List.prefix_cons_inj _).1 (prefix_of_reading spelt)).subset (List.mem_cons_self (a := true))
    · rw [reading_eq_some.2 ((List.prefix_cons_inj _).2 shown)]
      rfl

/-- The programs carry out the loop over the entries in the cells. -/
private theorem Told.Answers.loops {i : Told 𝒢} {κ A t : ℕ} {round last : BinaryTree}
    (answers : i.Answers κ t round last) (short : i.Short κ) (x : i.Data)
    {z : BitVec (i.𝒞.inputQubits + i.𝒞.outputQubits + i.𝒞.otherQubits)}
    (input : ∀ k < i.𝒞.inputQubits, z.getLsbD k = (bitsOf x).getD k false)
    (sound : Told.Sound x (entries i.𝒞.inputQubits i.n i.b z)) :
    Chain.Loops ⟨i.𝒞, i.n, i.b, i.r * κ + κ, i.r * κ, A, t, round, last⟩ z.getLsbD (entries i.𝒞.inputQubits i.n i.b z)
      splitRound (0, []) (Told.result x) (i.output κ) := by
  set P : Chain 𝒢 := ⟨i.𝒞, i.n, i.b, i.r * κ + κ, i.r * κ, A, t, round, last⟩
  have reached k := sound.reached k
  have fills := length_inCells_slots (κ := κ) (short.fitsIn (reached i.n)).1
  refine ⟨fills, fun k hk u length shown => ?_, fun c u cell length shown => ?_⟩
  · obtain ⟨begins, entry, state⟩ := i.reads x input (c := P.cell z.getLsbD k) (by simp [Chain.cell, P]) shown
    have member : (entries (ι := i.I.T) i.𝒞.inputQubits i.n i.b z)[k]? =
        some ((Common.reading (P.cell z.getLsbD k)).getD 1) := by
      simp [entries, show k < i.n from hk, Chain.cell, P]
    have next := (answers x _ (by simp [Chain.cell, P, length, add_assoc]) begins (state ▸ reached k)).2
      (entry ▸ List.forall_mem_singleton.2 (sound _ (List.mem_of_getElem? member)))
    refine ⟨(short x _ (reached (k + 1))).1.le.trans le_add_self, ?_⟩
    rw [entry, state] at next
    rwa [List.take_add_one, member, Option.toList_some, List.foldl_concat]
  · obtain ⟨begins, -, state⟩ := i.reads x input cell shown
    have result := (answers x _ (by simp [P, length, cell, add_assoc]) begins (state ▸ reached i.n)).1
    refine ⟨List.length_append.trans_le (Nat.add_le_add fills.le (short x _ (reached i.n)).2.le), ?_⟩
    rwa [state] at result

/-- At the end the input register and the output register are in use. -/
public theorem _root_.QL.Common.QuantumCircuit.SpaceAtMost.registers_le {G : Type} [Gates G]
    {𝒞 : Common.QuantumCircuit G} {s : ℝ} (space : 𝒞.SpaceAtMost s) :
    ((𝒞.inputQubits + 𝒞.outputQubits : ℕ) : ℝ) ≤ s := by
  refine le_trans (Nat.cast_le.2 ?_) (space 𝒞.steps.length)
  refine le_trans ?_ (Set.ncard_le_ncard (s := Set.range (Fin.castAdd 𝒞.otherQubits)) ?_)
  · simp [Set.ncard_range_of_injective (Fin.castAdd_injective ..)]
  · rintro _ ⟨q, rfl⟩
    exact .inr (.inr ⟨le_rfl, q.2⟩)

/-- The further qubits of the loop increase the space by a factor. -/
private theorem space_le {P : Chain 𝒢} {s F : ℝ} (space : P.C.SpaceAtMost s) (one : 1 ≤ P.C.inputQubits)
    (few : P.n ≤ P.C.outputQubits) (factor : ((2 * P.m + P.A + P.b + 3 + 1 : ℕ) : ℝ) ≤ F) :
    s + (P.m + P.C.outputQubits + P.b + ((P.n + 1) * P.m + P.A + 2) : ℕ) ≤ s * F := by
  have registers := space.registers_le
  have more : P.m + P.C.outputQubits + P.b + ((P.n + 1) * P.m + P.A + 2) ≤ (P.C.inputQubits + P.C.outputQubits) *
      (2 * P.m + P.A + P.b + 3) := by
    nlinarith [Nat.mul_le_mul_right P.m (show P.n + 1 ≤ P.C.inputQubits + P.C.outputQubits by omega),
      Nat.mul_le_mul_right (P.m + P.A + P.b + 2) (show 1 ≤ P.C.inputQubits + P.C.outputQubits by omega)]
  have zero : 0 ≤ s := (Nat.cast_nonneg _).trans registers
  calc _ ≤ s + s * (2 * P.m + P.A + P.b + 3 : ℕ) := by
        gcongr
        exact (Nat.cast_le.2 more).trans (by rw [Nat.cast_mul]; gcongr)
    _ ≤ _ := by
      grw [← factor]
      push_cast
      linarith

section
variable {P : Chain 𝒢} (W : 𝒢.Wording) {B F : ℕ} (within : ∀ k, (P.gate k).Within B)
  (factor : 20 * gateBound B + 2 * P.m + P.A + 3 ≤ F)
include within factor

/-- The rounds increase the size by a factor. -/
private theorem size_le (fits : P.Fits) (one : 1 ≤ P.C.inputQubits) (few : P.n ≤ P.C.outputQubits) :
    (P.circuit W).size ≤ P.C.size * F :=
  have rounds : P.n + 1 ≤ P.C.size := by unfold Common.QuantumCircuit.size; omega
  calc _ ≤ P.C.size + (P.n + 1) * (20 * gateBound B + P.m) + 1 * (P.m + P.A + 2) := by
        simpa only [one_mul, add_assoc] using fits.size_circuit W within
    _ ≤ P.C.size + P.C.size * (20 * gateBound B + P.m) + P.C.size * (P.m + P.A + 2) := by gcongr; omega
    _ = P.C.size * (20 * gateBound B + 2 * P.m + P.A + 3) := by ring
    _ ≤ _ := by gcongr

/-- Each round has at most `F` operations. -/
private theorem operations_le : (P.circuit W).steps.length ≤ (P.C.steps.length + P.n + 1) * F :=
  calc _ ≤ P.C.steps.length * 1 + (P.n + 1) * (20 * gateBound B) := by simpa using Chain.length_steps W within
    _ ≤ P.C.steps.length * F + (P.n + 1) * F := by gcongr <;> omega
    _ = _ := by ring

end

/-- Proof of 36.5 for a circuit that is given by its gates: ONE program computes the operations from those of the given
circuit. -/
public theorem splitting_over {table : BinaryTree} (words : 𝒢.Worded table) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), SplittingOver 𝒢 s.det C := by
  obtain ⟨W, known⟩ := words
  obtain ⟨κ, hκ, wide⟩ := exists_length (𝒢 := 𝒢)
  obtain ⟨t, round, last, ht, hr, hl, answers⟩ := exists_programs hκ
  have all := poly_data_told (𝒢 := 𝒢)
  unpack all with rank hT program parameters hn ha hb
  have ho := rank.un_mul hκ
  let m (i : Told 𝒢) := i.r * κ i + κ i
  have hm : PolyU (told 𝒢) m := ho.un_add hκ
  obtain ⟨B, hB, le⟩ := (QCtx.Fine.of hT all.2).ok.unary _
    (hr.leafCount.add (hl.leafCount.add (ht.bd.add (ha.bd.add (hb.bd.add hm.bd)))))
  let P (i : Told 𝒢) : Chain 𝒢 := ⟨i.𝒞, i.n, i.b, m i, i.r * κ i, ancBound (B i), t i, round i, last i⟩
  have within i k : ((P i).gate k).Within (B i) := by
    have := le i
    simp only [leafCount, enc_val] at this
    simp only [Chain.gate, Chain.code, Chain.reads, Gate.Within, Gate.Fits, List.length_map, List.length_append,
      List.length_range, P]
    split <;> omega
  have fits i : (P i).Fits :=
    ⟨le_self_add, i.gen.cells.2, fun k => Circ.anc_le (List.forall_mem_singleton.2 (within i k))⟩
  obtain ⟨registers, steps⟩ := Common.QuantumCircuit.streams_of_described program hT parameters (·.gen.listed)
  have spare : PolyU (told 𝒢) fun i => ancBound (B i) := by poly [ancBound]
  have gates : PolyU (told 𝒢) fun i => gateBound (B i) := by poly [gateBound]
  obtain ⟨s, C, lists⟩ := (Chain.listed known all.2 fits steps ha registers.fst registers.snd
    hn hb hm ho.toPoly spare ht hr hl).exists_listedBy all.2
    (((((PBd.const 20).mul gates.bd).add ((PBd.const 3).mul hm.bd)).add spare.bd).add (hb.bd.add (.const 4)))
    .refl short
  refine ⟨s, C, fun I r β n b T p ok d q 𝒞 sp gen space => ?_⟩
  let i : Told 𝒢 := input%
  have ⟨valid, _, _, ⟨pos, cells⟩, wf, returns⟩ := gen
  have sound (x : i.Data) {l} (occurs : (executed 𝒞 n b x).Occurs l) : Told.Sound x l := by
    obtain ⟨K, law, inside, -⟩ := (returns x).2
    rw [GenQuery.group, (valid _ x.2.2).term_zero] at inside
    exact inside _ (law.mem_support.2 occurs)
  refine ⟨⟨κ i, (wide i).1, fun x K law y mem => ?_, fun ⟨x₀⟩ => ?_⟩, fun x => ?_⟩
  · obtain ⟨l, occurs, computed⟩ := Trial.occurs_bind.1 (law.mem_support.1 mem)
    have value := (Trial.HasLaw.fold l splitRound (0, []) n _).mem_support.2 computed
    rw [PMF.mem_support_pure_iff] at value
    exact value ▸ (wide i).2.fitsIn ((sound x occurs).reached n)
  · obtain ⟨written, bound⟩ := lists i
    have few : n ≤ 𝒞.outputQubits := (Nat.le_mul_of_pos_right _ pos).trans cells
    have one : 1 ≤ 𝒞.inputQubits := by
      have : (bitsOf x₀).length + 1 = 2 * (enc x₀).size := BinaryTree.length_prefixCode _
      have : (bitsOf x₀).length ≤ 𝒞.inputQubits := (returns x₀).1
      omega
    have real : ((T + 2) ^ C : ℕ) = (T + 2 : ℝ) ^ C := by push_cast; rfl
    have factor : 20 * gateBound (B i) + 2 * m i + ancBound (B i) + 3 ≤ (T + 2) ^ C := le_trans (by omega) bound
    have size := size_le W (within i) factor (fits i) one few
    have room := space_le (P := P i) (F := (T + 2) ^ C) space one few
      (mod_cast le_trans (by dsimp only [P, i, id]; omega) bound)
    refine ⟨(P i).circuit W, ⟨(P i).begins W, operations_le W (within i) factor⟩, real ▸ written, rfl, mod_cast size,
      ((fits i).spaceLe W space).mono room, (fits i).carriesOut W wf (returns · |>.1) (fun x x' same => ?input)
        (l := fun _ => entries 𝒞.inputQubits n b) fun x z occurs input => ?rounds⟩
    · have begins (y : i.Data) (e : ∀ k < 𝒞.inputQubits, (bitsOf x).getD k false = (bitsOf y).getD k false) :=
        (i.reads y e (c := .replicate b false) (m := 0) (l := []) List.length_replicate (.inl ⟨rfl, rfl⟩)).1
      exact eq_of_bitsOf_prefix (begins x fun _ _ => rfl) (begins x' same)
    · exact (answers i).loops (wide i).2 x input (sound x ⟨z, occurs, rfl⟩)
  · obtain ⟨K, law, inside, complete⟩ := (returns x).2
    have split := valid _ x.2.2
    refine splitting_law split.pair split.single law (split.term_zero ▸ inside) (split.term_zero ▸ complete)
      fun l mem => ?_
    obtain ⟨z, -, rfl⟩ := law.mem_support.1 mem
    exact (List.length_map _).trans_le List.length_range.le

end Pair

end QL
