/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Levels.Lwe
public import QLStatement.P03.Solvers
import QL.P03.Invert.End
import QL.Algo.Lattice.Basis.Babai
public import QL.P03.Invert.ThreeRuns
import QL.Algo.Lattice.Rat.Reduce

/-! # Paper 3, Section 20: solvers for SIVP and LWE that use a circuit coherently -/

public section

namespace QL.P03

open QL.Common Alg Real Matrix Euclid

variable {ι : Type} [Enc ι] {G : Type} [Gates G] [Gates.Matrices G] [Enc G]

variable (G) in
/-- The circuits of a form, if `τ` are the rotations and phase shifts of the templates. -/
noncomputable abbrev Form.circuits (τ : P02.Turns) [Form] : Circuits := ⟨Form.turns τ, Form.gates G⟩

theorem InForms.of_words [Gates.Lawful G] {τ} (words : Words G τ) {Φ : ∀ [Form] [Circuits], Prop}
    {Ψ : ∀ [Circuits], Prop}
    (both : ∀ φ : Form, @Φ φ (Form.circuits G τ)) (writers : @Ψ ⟨τ, .of G⟩) : InForms G @Φ @Ψ :=
  fun φ => ⟨Form.quickTurns words, both φ, by rintro rfl; exact writers⟩

/-! ## SIVP -/

theorem Solver.sivp_mono {n b b' x y : ℕ} {f f' : ℝ} {β : HBox x y} (h : Solver (SIVP n (2 ^ f)) b β) (le : f ≤ f')
    (le' : b' ≤ b) : Solver (SIVP n (2 ^ f')) b' β :=
  ⟨h.1, fun B hB s => (h.2 B hB (s.trans le')).trans (sivp_wins_mono (rpow_le_rpow_of_exponent_le one_le_two le) ..)⟩

theorem Solver.sivp_emb {n b x y : ℕ} {γ : ℝ} {β β' : HBox x y} {e} (emb : HBox.Emb β β' e)
    (h : Solver (SIVP n γ) b β) : Solver (SIVP n γ) b β' := ⟨emb.plain h.1, by simpa only [emb.orc] using h.2⟩

/-- The box is a solver for SIVP within `2^f` in rank `N`, for the instances of size at most `b`. -/
abbrev BySivp (N : ι → ℕ) (f : ι → ℝ) (b : ι → ℕ) : Cond ι := fun w β => Solver (SIVP (N w.1) (2 ^ f w.1)) (b w.1) β

/-- A box with `Hyp` yields an algorithm with at most `c` calls that solves SIVP within `2^f` in rank `r`,
except with probability `2^(-r)`; it follows the printed algorithm `P`. -/
abbrev ToSivp [HMode] [Phase] [Among] (Hyp : Cond ι) (r : ι → ℕ) (f : ι → ℝ) (c : ι → ℕ) (P : ∀ i, SivpText (r i)) :
    Prop :=
  ToAlg (I := fun i => RatMatrix (r i) (r i)) (O := fun i _ => Family (r i)) Hyp (fun _ => HasIndependentColumns)
    (fun i => Wins (SIVP (r i) (2 ^ f i)) fun _ => 1 - 2⁻¹ ^ r i) c P

section
variable [Gates.Lawful G] [Gates.Turned G] {Hyp Hyp' : Cond ι} {r c c' : ι → ℕ} {f f' : ι → ℝ}
  {P : ∀ i, SivpText (r i)}

theorem ToSivp.mono [HMode] [Phase] [Among] (h : ToSivp Hyp r f c P) (hyp : ∀ w β, Hyp' w β → Hyp w β)
    (le : ∀ i, f i ≤ f' i) (hc : PolyU (.of ι) c') (le' : ∀ i, c i ≤ c' i) : ToSivp Hyp' r f' c' P := by
  refine h.comp (φ := id) .self hyp (fun _ _ h => h) (fun i _ _ wins same B hB => ?_) hc le'
  rw [same B hB]
  exact (wins B hB).trans (sivp_wins_mono (rpow_le_rpow_of_exponent_le one_le_two (le i)) ..)

/-- The parameters and a basis. -/
abbrev BasisCtx (r : ι → ℕ) : Ctx := RedCtx (I := fun i => RatMatrix (r i) (r i)) fun _ => HasIndependentColumns

/-- CLOSING. The parameter `i` determines what is given, and the circuit. -/
theorem ToSivp.exists_both {τ₀} (words : Words G τ₀) {P : Circuits → ∀ i, SivpText (r i)}
    (h : ∀ [HMode] [Phase] [Among] [τ : Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow],
      ToSivp Hyp r f c (P τ)) {α : ι → Type} [∀ i, Enc (α i)]
    {u : ι → ℕ} {g : ∀ i, α i} {V : ι → QuantumCircuit G} (wf : ∀ i, (V i).WellFormed)
    (hyp : ∀ i E, Hyp (i, ⟨(V i).inputQubits⟩, ⟨(V i).outputQubits⟩) ((V i).box (wf i) (V i).blank E))
    (hi : Poly (told (ι := Σ i, {B : RatMatrix (r i) (r i) // HasIndependentColumns B}) (fun j => u j.1)
      fun j => ((g j.1, j.2.1), unary (V j.1).inputQubits, unary (V j.1).outputQubits)) fun j => j.1)
    (hu : Poly (.given g) g → Poly (.given g) u) (pos : ∀ i, 1 ≤ u i) :
    ∃ᵈ (s : MadeA) (s' : MadeM) (e : ℕ), ∀ _ : Form, ∀ i, (∀ Q : ℝ, c i ≤ Q →
      Both.Solves (.made s s' e) (u i) (g i) (V i) Q (SIVP (r i) (2 ^ f i)) (1 - 2⁻¹ ^ r i)) ∧
      ∀ L, HasIndependentColumns L → Both.Follows (.made s s' e) (u i) (g i, L) (V i)
      (P (Form.circuits G τ₀) i L) := by
  let κ := Σ i, {B : RatMatrix (r i) (r i) // HasIndependentColumns B}
  have input :=
    Poly.given (x := fun j : κ => (UnaryNumber.mk (u j.1), (g j.1, j.2.1), unary (V j.1).inputQubits,
      unary (V j.1).outputQubits))
  obtain ⟨s, s', e, uses⟩ := exists_obeying words h (κ := κ) (i := (·.1)) (x := (·.2.1)) (fun j => wf j.1) (·.2.2)
    (hi.mk input.snd.fst.snd) (fun given => (hu .given).le given.fst.le_given) (pos ·.1)
  refine ⟨s, s', e, fun φ => ?_⟩
  obtain ⟨E, _, red, uses⟩ := uses φ
  refine fun i => ⟨fun Q hQ B hB => ((uses ⟨i, B, hB⟩).1 Q hQ).mono fun μ hμ => ?_, fun L hL => (uses ⟨i, L, hL⟩).2⟩
  exact red.le_wins (hyp i E) hμ hB

end

theorem brisk_lllText {Γ : Ctx} {n : Γ.ι → ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {B : ∀ i, RatMatrix (n i) (n i)} (hB : Poly Γ B)
    (basis : ∀ i, HasIndependentColumns (B i)) :
    Brisk Γ ans fun i => lllText (colGram (B i)) :=
  have rows : PolyEnum Γ fun i => Fin (n i) := hB.enum_of_matrix
  have gram : Poly Γ fun i => colGram (B i) := by poly
  (feas_lllText gram fun i => (basis i).posDef).brisk
    ⟨_, lllRounds.bd gram, fun i => by simpa using (meets_lllText (ok := ⊤) (basis i).posDef).events⟩

/-- An LLL-reduced basis solves SIVP within `2^((n - 1)/2)`. -/
theorem lllOf_sol_SIVP {n : ℕ} {γ : ℝ} {B : RatMatrix n n} (hB : HasIndependentColumns B)
    (le : 2 ^ ((n - 1 : ℝ) / 2) ≤ γ) :
    (SIVP n γ).IsSolution B (lllOf B).col := by
  refine ⟨hB.isFull_lllOf, fun j => (hB.norm_lllOf_le j).trans ?_⟩
  have minimum_le := lam_mono (isLat_latP B) j.2 hB.rk_latP.ge
  exact mul_le_mul le minimum_le (lam_nonneg ..) (le_trans (by positivity) le)

/-! ## Algorithms for SIVP with their unitary implementations -/

/-- The box solves the instances of size at most `b`, except with probability `2^(-r)`. -/
abbrev BySure (r : ι → ℕ) (f : ι → ℝ) (b : ι → ℕ) : Cond ι := fun w => SureSolver (r w.1) (2 ^ f w.1) (b w.1)

section
variable [HMode] [Phase] [Among] {Hyp Hyp' Hyp₀ : Cond ι} {r c c' c₀ b b₀ : ι → ℕ} {f f' : ι → ℝ}
  {A A' : ∀ i, SivpAlg (r i)} {B : ι → Construction}

/-- A box with `Hyp` yields the algorithm `A`, with at most `c` calls, and its unitary implementation for the bases of
size at most `b`, with at most `c` copies. -/
structure SivpBy (Hyp : Cond ι) (r : ι → ℕ) (f : ι → ℝ) (c b : ι → ℕ) (A : ∀ i, SivpAlg (r i)) : Prop where
  text : ToSivp Hyp r f c fun i => (A i).text
  box : ToBox Hyp (BySure r f b) c b fun i => (A i).box (b i)

namespace SivpBy

theorem mono (h : SivpBy Hyp r f c b A) (hyp : ∀ w β, Hyp' w β → Hyp w β) (le : ∀ i, f i ≤ f' i)
    (hc : PolyU (.of ι) c') (le' : ∀ i, c i ≤ c' i) : SivpBy Hyp' r f' c' b A where
  text := h.text.mono hyp le hc le'
  box := h.box.mono hyp (fun w _ h => h.mono (rpow_le_rpow_of_exponent_le one_le_two (le w.1))) hc le'

theorem congr (h : SivpBy Hyp r f c b A) (e : ∀ i, A i = A' i) : SivpBy Hyp r f c b A' := funext e ▸ h

/-- Other parameters. -/
theorem comp (h : SivpBy Hyp r f c b A) {κ : Type} [Enc κ] {φ : κ → ι} (hφ : Poly (.of κ) φ) :
    SivpBy (fun w => Hyp (φ w.1, w.2)) (r ∘ φ) (f ∘ φ) (c ∘ φ) (b ∘ φ) fun j => A (φ j) where
  text :=
    have ⟨_, _, units⟩ := h.box
    h.text.comp hφ (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ wins same B hB => same B hB ▸ wins B hB)
      (units.count.le (.call hφ)) fun _ => le_rfl
  box := h.box.comp hφ

theorem provided {p : ι → Prop} (h : SivpBy Hyp r f c b A) (holds : ∀ i, p i) :
    SivpBy Hyp r f c b fun i => .provided (p i) (A i) where
  text := h.text.text fun i _ _ _ _ _ printed => ⟨holds i, printed⟩
  box := h.box.built fun i _ _ _ _ _ _ built => ⟨holds i, built⟩

/-- A value that depends on the parameter is recorded first, and the algorithm has the record among its parameters. -/
theorem stored {δ : Type} [Enc δ] {v : ι → δ} {Q : ∀ i, δ → SivpAlg (r i)} (line : List ℕ) (hv : Poly (.of ι) v)
    (h : SivpBy (ι := Recorded v) (fun w => Hyp (w.1.1.1, w.2)) (fun p => r p.1.1) (fun p => f p.1.1)
      (fun p => c p.1.1) (fun p => b p.1.1) fun p => Q p.1.1 (v p.1.1)) :
    SivpBy Hyp r f c b fun i => .stored line (v i) (Q i) where
  text := .stored (Q := fun i y => (Q i y).text) line hv h.text
  box := h.box.comp (φ := fun i => ⟨(i, v i), rfl⟩) ((Poly.self.mk hv).of_enc fun _ => rfl)

theorem dite {R : ι → Prop} [DecidablePred R] (hR : Poly (.of ι) R) (hc : PolyU (.of ι) c) (hb : PolyU (.of ι) b)
    (h₁ : SivpBy (Hyp.on R) (fun i => r i) (fun i => f i) (fun i => c i) (fun i => b i) fun i => A i)
    (h₂ : SivpBy (Hyp.on (¬R ·)) (fun i => r i) (fun i => f i) (fun i => c i) (fun i => b i) fun i => A i) :
    SivpBy Hyp r f c b A := ⟨.dite hR hc h₁.text h₂.text, .dite hR hc hb h₁.box h₂.box⟩

theorem ite {R : ι → Prop} {_ : DecidablePred R} (hR : Poly (.of ι) R) (hc : PolyU (.of ι) c) (hb : PolyU (.of ι) b)
    (h₁ : SivpBy (Hyp.on R) (fun i => r i) (fun i => f i) (fun i => c i) (fun i => b i) fun i => A i)
    (h₂ : SivpBy (Hyp.on (¬R ·)) (fun i => r i) (fun i => f i) (fun i => c i) (fun i => b i) fun i => A' i) :
    SivpBy Hyp r f c b fun i => if R i then A i else A' i :=
  dite hR hc hb (h₁.congr fun i => (ite_eq_left i.2).symm) (h₂.congr fun i => (ite_eq_right i.2).symm)

theorem afterWriting [Alphabet] [Alphabet.Built] (line : List ℕ) (h : SivpBy Hyp r f c b A) {a' o' U}
    (units : Units Hyp₀ Hyp c₀ a' o' B U) (emb : ∀ w β β' e, HBox.Emb β β' e → Hyp w β → Hyp w β')
    (ok : Template Alphabet.G → Prop := ⊤)
    (shape : ∀ [Spelling Alphabet.G] w, ok ((U w).template Alphabet.G) := by exact fun _ => trivial) :
    SivpBy Hyp₀ r f (fun i => c i * c₀ i) b fun i => (A i).afterWriting line (B i) ok :=
  ⟨h.text.fillWriting line units emb ok shape, h.box.fillUnits units fun _ _ _ _ => SureSolver.emb⟩

/-- In the ranks from `2` on the implementation is a solver. -/
theorem solver (h : SivpBy Hyp r f c b A) (hr : ∀ i, 2 ≤ r i) :
    ToBox Hyp (BySivp r f b) c b fun i => (A i).box (b i) := by
  obtain ⟨_, _, units⟩ := id h.box
  refine h.box.mono (fun _ _ h => h) (fun w β h => ⟨h.1, fun B hB le => le_trans ?_ (h.2 B hB le)⟩) units.count
    fun _ => le_rfl
  linarith [half_pow_le (K := ℝ) (hr w.1)]

end SivpBy

variable [HSlot.Listed] [tests : Fact HMode.allow] (plain : ∀ w β, Hyp w β → β.Plain) (hc : PolyU (.of ι) c)
  (hb : PolyU (.of ι) b)
include plain hc hb

/-- No call is made. -/
theorem sivpBy_alone {t : ∀ i, RatMatrix (r i) (r i) → Alg noInterface (Option (Family (r i)))}
    (time : Brisk (BasisCtx r) (fun _ => ⊤) fun z => t z.1.1 z.2.1)
    (sol : ∀ i L, HasIndependentColumns L → (t i L).Sure ⊤ (∃ v ∈ ·, (SIVP (r i) (2 ^ f i)).IsSolution L v)) :
    SivpBy Hyp r f c b fun i => .alone (t i) := by
  have text {c} (hc : PolyU (.of ι) c) : ToSivp Hyp r f c fun i L => .alone (t i L) :=
    .alone (A := fun i => SIVP (r i) (2 ^ f i)) time hc (by simp) sol
  refine ⟨text hc, ?_⟩
  have box := (text (.un_const 0)).exists_units hb (Post := BySure r f b)
    (fun _ _ _ _ plain wins same => ⟨plain, fun B hB le => same B hB le ▸ wins B hB⟩) tests.out
  exact ToBox.mono box (fun w β h => ⟨plain w β h, h⟩) (fun _ _ h => h) hc fun _ => Nat.zero_le _

/-- In rank `1` every basis is a solution. -/
theorem sivpBy_one (hr : ∀ i, r i = 1) (hf : ∀ i, 0 ≤ f i) :
    SivpBy Hyp r f c b fun _ => .alone fun L => some <$> .step [20, 3, 0] L.col := by
  have basis : Poly (BasisCtx r) fun z => z.2.1 := .var
  have rows : PolyEnum (BasisCtx r) fun z => Fin (r z.1.1) := basis.enum_of_matrix
  refine sivpBy_alone plain hc hb (.bind (.step _ (by poly)) (.pure (.some .var))) fun i => ?_
  rw [hr i]
  exact fun _ hL => .step_bind (.pure ⟨_, rfl, sol_rank_one (one_le_rpow one_le_two (hf i)) hL⟩)

/-- An LLL-reduced basis solves SIVP within `2^(r/2)`. -/
theorem sivpBy_lll (hf : ∀ i, r i / 2 ≤ f i) : SivpBy Hyp r f c b fun _ => .alone fun L =>
    (lllText (colGram L)).bind fun U => some <$> .step [20, 4, 0] (L * Uᵀ.map ((↑) : ℤ → ℚ)).col := by
  have basis : Poly (BasisCtx r) fun z => z.2.1 := .var
  have rows : PolyEnum (BasisCtx r) fun z => Fin (r z.1.1) := basis.enum_of_matrix
  refine sivpBy_alone plain hc hb
    ((brisk_lllText basis (·.2.2)).bind (.bind (.step _ (by poly)) (.pure (.some .var)))) fun i L hL => ?_
  refine (sure_lllText hL.posDef).bind fun _ e => e ▸ .step_bind (.pure ⟨_, rfl, lllOf_sol_SIVP hL ?_⟩)
  exact rpow_le_rpow_of_exponent_le one_le_two (by linarith [hf i])

end

/-! ## LWE -/

/-- A bound for the size of a basis of a `q`-ary lattice of rank `N` with entries between `0` and `q`. -/
@[expose] def qarySize (N q : ℕ) : ℕ := 2 * (3 * (N * N) + 1 + N * (3 * (N * N) + 1 + N * (2 * q.size + 8)))

/-- A bound for the size of `m` samples. -/
@[expose] def sampleSize (k m q p : ℕ) : ℕ :=
  2 * (3 * (m * m) + 1 + m * (3 * (k * k) + 1 + k * (6 * q.size + 5)) + (3 * (m * m) + 1 + m * (6 * p + 11)))

derive_poly unary askedSize sampleSize

theorem IsQary.size_le {N q : ℕ} {B : RatMatrix N N} (h : IsQary q B) : bitSize B ≤ qarySize N q :=
  (length_bitsOf_le B).trans (Nat.mul_le_mul_left 2 h.leafCount_le)

theorem size_samples_le {k m q p : ℕ} [NeZero q] (x : Samples (ZMod q) (ZMod (2 ^ p)) m k) :
    bitSize x ≤ sampleSize k m q p := by
  have entry (a : ZMod q) : leafCount a ≤ 6 * q.size + 5 := by
    have := leafCount_nat_le_of_lt (Nat.lt_size_self q)
    exact (leafCount_zmod_le a).trans (by omega)
  have digits (b : ZMod (2 ^ p)) : leafCount b ≤ 6 * p + 11 := by
    have := leafCount_nat_le_of_le (le_refl (2 ^ p))
    exact (leafCount_zmod_le b).trans (by omega)
  refine (length_bitsOf_le x).trans (Nat.mul_le_mul_left 2 (Nat.add_le_add ?_ ?_))
  · exact leafCount_vector_le (f := x.1.row) fun i => leafCount_vector_le fun j => entry _
  · exact leafCount_vector_le fun i => digits _

/-- `m` samples in dimension `k` modulo `q`, with `p` binary digits. -/
abbrev SamplesAt (k m q p : ι → ℕ) (i : ι) : Type := P02.Query (k i) (m i) (q i) (p i)

/-- `W` is a `1/2`-solver for `LWE_(k,m,q,α)` that reads `p` digits. -/
abbrev HalfSolver {k m q p : ℕ} [NeZero q] (α : ℝ)
    (W : RandomFunction (P02.Query k m q p) fun _ => Fin k → ZMod q) : Prop :=
  1 / 2 ≤ W.finds (uniformLaw _) (lweTorusAt m q p α)

/-- The same with room for the errors of gates. -/
abbrev RoomySolver {k m q p : ℕ} [NeZero q] (α : ℝ)
    (W : RandomFunction (P02.Query k m q p) fun _ => Fin k → ZMod q) : Prop :=
  0.51 ≤ W.finds (uniformLaw _) (lweTorusAt m q p α)

theorem RoomySolver.halfSolver {k m q p : ℕ} [NeZero q] {α : ℝ}
    {W W' : RandomFunction (P02.Query k m q p) fun _ => Fin k → ZMod q}
    (h : RoomySolver α W) (near : ∀ x, (W' x).totalVariation (W x) ≤ (tolerance : ℝ)) : HalfSolver α W' := by
  have close := PMF.tv_bind_le_of_forall (μ := uniformLaw (Fin k → ZMod q)) fun s _ =>
    (PMF.tv_map_le _ _ (s, ·)).trans (PMF.tv_bind_le_of_forall (μ := lweTorusAt m q p α s) fun x _ =>
      (PMF.tv_comm ..).trans_le (near x))
  have le := (PMF.pr_le_add_tv _ _ {z | z.2 = some z.1}).trans (add_le_add_right close _)
  norm_num [tolerance] at le
  unfold RoomySolver HalfSolver RandomFunction.finds at *
  linarith

/-- The algorithm is a `1/2`-solver. -/
abbrev Both.HalfSolves [Form] {β : Type} [Enc β] (A : Both) (u : ℕ) (a : β) (V : QuantumCircuit G) (Q : ℝ) (k m q p : ℕ)
    [NeZero q] (α : ℝ) : Prop :=
  ∃ W : RandomFunction (P02.Query k m q p) fun _ => Fin k → ZMod q, (∀ x, A.Returns u (a, x) V Q (W x)) ∧ HalfSolver α W

theorem RoomySolver.halfSolves [Form] {β : Type} [Enc β] {A : Both} {u : ℕ} {a : β} {V : QuantumCircuit G} {Q : ℝ}
    {k m q p : ℕ} [NeZero q] {α : ℝ} {W : RandomFunction (P02.Query k m q p) fun _ => Fin k → ZMod q}
    (h : RoomySolver α W) (uses : ∀ x, A.Uses u (a, x) V Q fun μ => μ.totalVariation (W x) ≤ tolerance) :
    A.HalfSolves u a V Q k m q p α := by
  choose W' near returns using uses
  exact ⟨W', returns, h.halfSolver near⟩

/-- A box with `Hyp` yields a `1/2`-solver for `LWE_(k,m,q,α)` with at most `c` calls, which follows `P`. -/
abbrev ToLwe [HMode] [Phase] [Among] (Hyp : Cond ι) (k m q p : ι → ℕ) [∀ i, NeZero (q i)] (α : ι → ℝ) (c : ι → ℕ)
    (P : ∀ i, LweText (k i) (m i) (q i) (p i)) : Prop :=
  ToAlg (I := SamplesAt k m q p) (O := fun i _ => Fin (k i) → ZMod (q i)) Hyp (fun _ _ => True)
    (fun i => RoomySolver (α i)) c P 0

/-- The oracle that agrees with `𝒪` on the bases of size at most `b` and solves the other instances. -/
private theorem exists_solves_clip {N b g : ℕ} {γ : ℝ} (one_le : 1 ≤ γ) (le : γ ≤ 2 ^ g)
    {𝒪 : RandomFunction (RatMatrix N N) fun _ => Family N}
    (h : ∀ B, HasIndependentColumns B → bitSize B ≤ b → 2 / 3 ≤ (SIVP N γ).wins B (𝒪 B)) :
    ∃ 𝒪' : RandomFunction (RatMatrix N N) fun _ => Family N,
      𝒪'.Solves (SIVP N γ) (2 / 3) ∧ ∀ B, bitSize B ≤ b → 𝒪' B = 𝒪.clip (solBd g) B :=
  exists_solves (total_SIVP one_le) fun B hB small => (h B hB small).trans_eq ((fits_SIVP le).wins_clip hB _).symm

variable {Hyp Hyp' : Cond ι} {k d m q p c c' b : ι → ℕ} [∀ i, NeZero (q i)] {α f : ι → ℝ}
  {P : ∀ i, LweText (k i) (m i) (q i) (p i)}

/-- The box is a `1/2`-solver without advice for `LWE_(k,m,q,α)` that reads `p` digits, with room for errors. -/
abbrev ByLwe (k m q p : ι → ℕ) [∀ i, NeZero (q i)] (α : ι → ℝ) : Cond ι := fun w β =>
  β.Plain ∧ RoomySolver (α w.1) (β.orc (SamplesAt k m q p w.1) fun _ => Fin (k w.1) → ZMod (q w.1))

omit [Enc ι] in
theorem ByLwe.by {α : ι → ℚ} {w β} (h : ByLwe k m q p (fun i => α i) w β) :
    LweArgs.By ⟨k w.1, m w.1, q w.1, p w.1, α w.1, 1 / 2, true⟩ β :=
  ⟨h.1, inferInstance, le_trans (by norm_num) h.2⟩

/-- The classical algorithms `s` run a solver for SIVP three times; they are `1/2`-solvers for LWE. -/
structure Thrice (k m q p : ι → ℕ) [∀ i, NeZero (q i)] (α f : ι → ℝ) (b : ι → ℕ)
    (s : ∀ i, SamplesAt k m q p i → Alg (SivpAsk (m i)) (Option (Fin (k i) → ZMod (q i)))) : Prop where
  fast : Fast ((Ctx.of ι).ext (SamplesAt k m q p) fun _ _ => True) (fun z => solBd (p z.1)) fun z => s z.1 z.2.1
  calls : ∀ i x, True → (s i x).total (askAns (solBd (p i))) (Sum.elim 0 1) ≤ (3 : ℕ)
  goal : ∀ w β, BySivp m f b w β → ∀ W : RandomFunction _ fun _ => Fin (k w.1) → ZMod (q w.1),
    (∀ x, True → (s w.1 x).Dist (askLaws (solBd (p w.1)) (β.orc _ fun _ => Family (m w.1)).spec) (W x)) →
      RoomySolver (α w.1) W

/-- The box is run three times. -/
theorem Thrice.toLwe [HMode] [Phase] [Among] {s} (h : Thrice k m q p α f b s) :
    ToLwe (BySivp m f b) k m q p α (fun _ => 3) fun i x => .asking (solBd (p i)) (s i x) :=
  .of_fast (bd := fun i _ => solBd (p i)) h.fast (.const _) h.calls h.goal

/-- «its unitary implementation can be chosen so that it contains three copies of that of the oracle». -/
theorem Thrice.exists_units [HMode] [Phase] [Among] [HSlot.Listed] {s} (h : Thrice k m q p α f b s)
    (hb : PolyU (.of ι) fun i => sampleSize (k i) (m i) (q i) (p i)) (allow : HMode.allow := by trivial) :
    ∃ o' U, Units (BySivp m f b) (ByLwe k m q p α) (fun _ => 3) (fun w => sampleSize (k w.1) (m w.1) (q w.1) (p w.1)) o'
      (fun i => threeCopies fun x => .asking (solBd (p i)) (s i x)) U ∧ ∀ w, (U w).OnFixed := by
  obtain ⟨o, U, units, fixed⟩ := Units.of_fast (bd := fun i _ => solBd (p i)) (c := fun _ => 3) (allow := allow)
    (copies := fun _ => (· = [false, false, false])) (listed := fun _ => rfl)
    (Goal := fun i => RoomySolver (α i)) h.fast (.const _) h.calls h.goal hb (Post := ByLwe k m q p α)
    fun i _ _ W plain solver same => ⟨plain, (funext fun x => same x trivial (size_samples_le x)) ▸ solver⟩
  have all i : (fun x : SamplesAt k m q p i => True ∧ bitSize x ≤ sampleSize (k i) (m i) (q i) (p i)) = ⊤ :=
    funext fun x => eq_true ⟨trivial, size_samples_le x⟩
  simp only [all] at units
  exact ⟨o, U, units.mono (fun w β h => ⟨h.1, h⟩) (fun _ _ h => h) units.count fun _ => le_rfl, fixed⟩

/-- An output is a vector modulo `q`. -/
private theorem fast_secret {s : ∀ i, SamplesAt k m q p i → Alg (SivpAsk (m i)) (Option (Fin (k i) → ZMod (q i)))}
    (hm : ∀ i, 0 < m i) (hk : ∀ i, 0 < k i)
    (h : Fast ((Ctx.of ι).ext (SamplesAt k m q p) fun _ _ => True) (fun z => solBd (p z.1)) fun z => s z.1 z.2.1) :
    Fast ((Ctx.of ι).ext (SamplesAt k m q p) fun _ _ => True) (fun z => solBd (p z.1)) fun z => s z.1 z.2.1 :=
  have samples : Poly ((Ctx.of ι).ext (SamplesAt k m q p) fun _ _ => True) fun z => z.2.1 := .var
  { brisk := h.brisk.resize ((small_secret samples (hm ·.1) (hk ·.1)).option.mono fun _ _ _ _ _ => trivial)
    readable := h.readable }

/-- P03 Lemma 19.3, for a box that solves the instances that are asked. -/
theorem thrice_solve (H : ∀ i, InvertRange (2 ^ 8) (m i) (k i) (q i) (p i) (α i) (2 ^ f i) (1 / 4))
    (hb : ∀ i, qarySize (m i) (q i) ≤ b i) : Thrice k m q p α f b fun _ x => solve query x where
  fast := fast_secret (s := fun _ x => solve query x) (fun i => (H i).pos.1) (fun i => (H i).pos.2)
    (threeRunsBy.time .var (fun z => (H z.1).pos.1) fun z => (H z.1).pos.2)
  calls _ x _ := total_eq_queryPrice.trans_le (mod_cast threeRunsBy.calls x _)
  goal w β hβ W law := by
    obtain ⟨𝒪, solves, agrees⟩ := exists_solves_clip (H w.1).one_le_factor (H w.1).le_two_pow hβ.2
    obtain ⟨W', law', finds⟩ := threeRunsBy.finds (H w.1) solves fun B hB =>
      agrees _ (hB.size_le.trans (hb _)) ▸ dist_query B
    exact (funext fun x => (law' x).unique (law x trivial) : W' = W) ▸ finds

/-- The same in a smaller dimension (proof of Theorem 20.1 (c)). -/
theorem thrice_solvePadded (hd : PolyU (.of ι) d) (hk : ∀ i, 0 < k i)
    (H : ∀ i, InvertRange (2 ^ 8) (m i) (k i + d i) (q i) (p i) (α i) (2 ^ f i) (1 / 4))
    (hb : ∀ i, qarySize (m i) (q i) ≤ b i) : Thrice k m q p α f b fun i x => solvePadded (d i) query x where
  fast := fast_secret (s := fun i x => solvePadded (d i) query x) (fun i => (H i).pos.1) hk
    (fast_solvePadded .var (fun z => (H z.1).pos.1) (fun z => hk z.1) hd.weaken)
  calls _ _ _ := total_eq_queryPrice.trans_le (mod_cast wp_solvePadded)
  goal w β hβ W law := by
    obtain ⟨𝒪, solves, agrees⟩ := exists_solves_clip (H w.1).one_le_factor (H w.1).le_two_pow hβ.2
    obtain rfl : paddedLaw 𝒪 (d w.1) = W := funext fun x =>
      (dist_solvePadded fun B hB => agrees _ (hB.size_le.trans (hb _)) ▸ dist_query _).unique (law x trivial)
    exact (H w.1).finds_solvePadded solves

section
variable [HMode] [Phase] [Among]

theorem ToLwe.mono (h : ToLwe Hyp k m q p α c P) (hyp : ∀ w β, Hyp' w β → Hyp w β) (hc : PolyU (.of ι) c')
    (le : ∀ i, c i ≤ c' i) : ToLwe Hyp' k m q p α c' P := by
  refine h.comp (φ := id) .self hyp (fun _ _ h => h) (fun _ W W' solver same => ?_) hc le
  obtain rfl : W' = W := funext fun x => same x trivial
  exact solver

/-- A box with `Hyp` yields a solver for SIVP, and three runs of this solver yield a `1/2`-solver for LWE; there are
at most `c` calls. -/
@[expose] def ViaSivp (Hyp : Cond ι) (k m q p : ι → ℕ) [∀ i, NeZero (q i)] (α : ι → ℝ) (c : ι → ℕ)
    (R : ∀ i, LweBySivp (k i) (m i) (q i) (p i) → SivpAlg (m i) → Prop) : Prop :=
  ∃ f s c₀ A, let b i := askedSize (m i) (q i)
    Thrice k m q p α f b s ∧ SivpBy Hyp m f c₀ b A ∧ (∀ i, 2 ≤ m i) ∧ PolyU (.of ι) c ∧ (∀ i, 3 * c₀ i ≤ c i) ∧
      ∀ i, R i (s i) (A i)

theorem ViaSivp.toLwe [Circuits] [Alphabet.Built] {R} (h : ViaSivp Hyp k m q p α c R) :
    ToLwe Hyp k m q p α c fun i => viaSivp (p i) (R i) :=
  have ⟨_, _, _, _, thrice, sivp, rank, hc, le, printed⟩ := h
  have ⟨_, _, units⟩ := sivp.solver rank
  have composed := thrice.toLwe.fillWriting [20, 1, 40] units fun _ _ _ _ => Solver.sivp_emb
  (ToLwe.mono composed (fun _ _ h => h) hc le).text fun i _ _ _ _ _ h => ⟨_, _, printed i, h⟩

/-- The solver as a circuit: the implementation of the solver for SIVP is put in for the three copies. -/
theorem ViaSivp.toBox [HSlot.Listed] [tests : Fact HMode.allow] {R} (h : ViaSivp Hyp k m q p α c R)
    (hb : PolyU (.of ι) fun i => sampleSize (k i) (m i) (q i) (p i)) :
    ToBox Hyp (ByLwe k m q p α) c (fun i => sampleSize (k i) (m i) (q i) (p i))
      fun i => viaSivpCircuit (p i) (R i) := by
  obtain ⟨_, _, _, _, thrice, sivp, rank, hc, le, printed⟩ := h
  obtain ⟨o', U, three, -⟩ := thrice.exists_units hb tests.out
  have box : ToBox _ _ _ (fun i => sampleSize (k i) (m i) (q i) (p i)) _ := ⟨o', U, three⟩
  have filled := box.fill (sivp.solver rank)
    fun _ _ _ _ emb h => ⟨emb.plain h.1, by simpa only [emb.orc] using h.2⟩
  exact (filled.mono (fun _ _ h => h) (fun _ _ h => h) hc le).built
    fun i _ _ _ _ _ _ ⟨_, _, 𝓢, built⟩ => ⟨_, _, _, _, 𝓢, printed i, built⟩

end

/-- CLOSING. -/
theorem ToLwe.exists_both [Gates.Lawful G] [Gates.Turned G] {τ₀} (words : Words G τ₀)
    {P : Circuits → ∀ i, LweText (k i) (m i) (q i) (p i)}
    (h : ∀ [HMode] [Phase] [Among] [τ : Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow],
      ToLwe Hyp k m q p α c (P τ)) {δ : ι → Type}
    [∀ i, Enc (δ i)] {u : ι → ℕ} {g : ∀ i, δ i} {V : ι → QuantumCircuit G} (wf : ∀ i, (V i).WellFormed)
    (hyp : ∀ i E, Hyp (i, ⟨(V i).inputQubits⟩, ⟨(V i).outputQubits⟩) ((V i).box (wf i) (V i).blank E))
    (hi : Poly (told (ι := Σ i, SamplesAt k m q p i) (fun j => u j.1)
      fun j => ((g j.1, j.2), unary (V j.1).inputQubits, unary (V j.1).outputQubits)) fun j => j.1)
    (hu : Poly (.given g) g → Poly (.given g) u) (pos : ∀ i, 1 ≤ u i) :
    ∃ᵈ (s : MadeA) (s' : MadeM) (e : ℕ), ∀ _ : Form, ∀ i, (∀ Q : ℝ, c i ≤ Q →
      Both.HalfSolves (.made s s' e) (u i) (g i) (V i) Q (k i) (m i) (q i) (p i) (α i)) ∧
      ∀ x, Both.Follows (.made s s' e) (u i) (g i, x) (V i) (P (Form.circuits G τ₀) i x) := by
  let κ := Σ i, SamplesAt k m q p i
  have input :=
    Poly.given (x := fun j : κ => (UnaryNumber.mk (u j.1), (g j.1, j.2), unary (V j.1).inputQubits,
      unary (V j.1).outputQubits))
  obtain ⟨s, s', e, uses⟩ := exists_obeying words h (κ := κ) (i := (·.1)) (x := (·.2)) (fun j => wf j.1)
    (fun _ => trivial) (hi.mk input.snd.fst.snd) (fun given => (hu .given).le given.fst.le_given) (pos ·.1)
  refine ⟨s, s', e, fun φ => ?_⟩
  obtain ⟨E, _, red, uses⟩ := uses φ
  refine fun i => ⟨fun Q hQ => ?_, fun x => (uses ⟨i, x⟩).2⟩
  obtain ⟨W, solver, near⟩ := red.near _ _ (hyp i E) rfl
  exact solver.halfSolves fun x => ((uses ⟨i, x⟩).1 Q hQ).mono (near x)

end QL.P03
