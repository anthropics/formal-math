/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Applied
public import QLStatement.Base.Tie.Given.Several
import QL.Quantum.Texts.Calls.Trusted
import QL.Quantum.Listing.Written.Counted
import QL.Quantum.Built.OneCircuit.Written
import QL.Quantum.Stages.Trial
import QL.Quantum.Listing.Written.Gates
public import QLStatement.Base.Tie.Given.Templates
public import QL.Quantum.Stages.Rules.Basic
public import QLStatement.Base.Model.Lawful

/-! # Lists of linear operations apply the operator of the staged circuit

So a written circuit and a template have the output law of the staged circuit that they carry out. -/

public section

namespace QL.Consistency

open Matrix Deferred

section
variable {n : ℕ} {G Λ X : Type} [DecidableEq Λ] {run : G → (Λ → ℂ) → Λ → ℂ} {bits : Λ → BitVec n} {T}
  {l : List G} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay : Layout Λ A} {lay' : Layout Λ B}

section
omit [DecidableEq Λ]

/-- The basis states in `S` occur and lie at distinct places. -/
private def Apart (lay : Layout Λ A) (S : Set (Σ x, A x)) : Prop :=
  (∀ a ∈ S, (lay a).isSome) ∧ S.InjOn lay

/-- The basis states that `U` reaches from `S`. -/
private def reached (U : ∀ x, Matrix (B x) (A x) ℂ) (S : Set (Σ x, A x)) : Set (Σ x, B x) :=
  {b | ∃ a, ⟨b.1, a⟩ ∈ S ∧ U b.1 b.2 a ≠ 0}

private theorem Apart.mono {S S' : Set (Σ x, A x)} (h : Apart lay S) (sub : S' ⊆ S) : Apart lay S' :=
  ⟨fun a ha => h.1 a (sub ha), h.2.mono sub⟩

/-- The same basis states under other names. -/
private theorem Apart.comap {X' : Type} {A' : X' → Type} {f : (Σ x, A' x) → Σ x, A x} {S} (h : Apart lay S)
    (inj : f.Injective) : Apart (fun a => lay (f a)) (f ⁻¹' S) :=
  ⟨fun _ => h.1 _, fun _ ha _ ha' e => inj (h.2 ha ha' e)⟩

private theorem Apart.of_comap {X' : Type} {A' : X' → Type} {f : (Σ x, A' x) → Σ x, A x} {S S'}
    (h : Apart (fun a => lay (f a)) S') (sub : S ⊆ f '' S') : Apart lay S :=
  .mono ⟨Set.forall_mem_image.2 h.1, h.2.image_of_comp⟩ sub

open Classical in
private theorem reached_one (S : Set (Σ x, A x)) : reached (fun _ => 1) S = S := by
  ext ⟨x, b⟩
  refine ⟨fun ⟨a, ha, ne⟩ => ?_, fun hb => ⟨b, hb, by simp⟩⟩
  obtain rfl : b = a := by_contra fun off => ne (one_apply_ne off)
  exact ha

variable {P : Type} {H : Hardware P Λ} {p : P}

variable (H) in
/-- After a step the basis states lie at distinct places, and those that are reached occur. -/
@[expose] def Separates : Prop :=
  ∀ ⦃p X⦄ ⦃A B : X → Type⦄ ⦃U : ∀ x, Matrix (B x) (A x) ℂ⦄ ⦃lay lay'⦄, H.applies p U lay lay' →
    (∀ b b' z, lay' b = some z → lay' b' = some z → b = b') ∧
      ∀ x a, (lay ⟨x, a⟩).isSome → ∀ b, U x b a ≠ 0 → (lay' ⟨x, b⟩).isSome

private theorem Apart.of_applies (separates : Separates H) (h : H.applies p U lay lay') {S} (apart : Apart lay S) :
    Apart lay' (reached U S) := by
  have occurs b : b ∈ reached U S → (lay' b).isSome := fun ⟨a, ha, ne⟩ => (separates h).2 _ a (apart.1 _ ha) _ ne
  refine ⟨occurs, fun b hb b' _ e => ?_⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (occurs b hb)
  exact (separates h).1 b b' z hz (e ▸ hz)

/-- The segments keep apart the basis states that the circuit reaches from basis states that lie apart. -/
private theorem Apart.of_compiles (separates : Separates H) {D : ∀ x, Staged (A x) (B x)} (h : Compiles H p D lay lay')
    {S} (apart : Apart lay S) (idles : H.Idles := by exact ⟨id⟩) : Apart lay' (reached (fun x => (D x).mat) S) := by
  classical
  induction h with
  | step h => exact apart.of_applies separates h
  | measured h => exact apart.of_applies separates (idles.idle h)
  | holds | only => exact apart.mono (reached_one _).le
  | seq _ _ ih ih' =>
    refine (ih' (ih apart)).mono fun c ⟨a, ha, ne⟩ => ?_
    obtain ⟨b, hb⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero ne)
    exact ⟨b, ⟨a, ha, right_ne_zero_of_mul hb⟩, left_ne_zero_of_mul hb⟩
  | ctl _ ih =>
    refine (ih (apart.comap (Equiv.sigmaAssoc _).injective)).of_comap (f := Equiv.sigmaAssoc _) ?_
    rintro ⟨x, k', b⟩ ⟨⟨k, a⟩, ha, ne⟩
    obtain rfl : k' = k := by_contra fun off => ne (blockDiagonal'_apply_ne _ _ _ off)
    exact ⟨⟨⟨x, k'⟩, b⟩, ⟨a, ha, fun zero => ne ((blockDiagonal'_apply_eq ..).trans zero)⟩, rfl⟩
  | named _ ih | guarded _ _ _ ih => exact ih apart
  | @settled _ _ _ _ D _ _ _ _ _ _ src tgt onward ih =>
    have start a (ha : a ∈ S) := (src a).resolve_right (Option.isSome_iff_ne_none.1 (apart.1 a ha))
    have occurs b (hb : b ∈ reached (fun x => (D x).mat) S) :=
      have ⟨a, ha, ne⟩ := hb; onward b.1 a b.2 ne (apart.1 _ ha)
    have final b hb := (tgt b).resolve_right (Option.isSome_iff_ne_none.1 (occurs b hb))
    exact ⟨occurs, (ih ⟨fun a ha => start a ha ▸ apart.1 a ha, apart.2.congr start⟩).2.congr fun b hb =>
      (final b hb).symm⟩
  | before h _ ih => exact ih (reached_one S ▸ apart.of_applies separates h)
  | after _ h ih => exact ((ih apart).of_applies separates h).mono (reached_one _).ge
  | occurring φ inj _ src _ ih =>
    have names {A : _ → Type} : (Sigma.map (β₂ := A) φ fun _ => id).Injective :=
      inj.sigma_map fun _ => Function.injective_id
    refine (ih (apart.comap names)).of_comap (f := Sigma.map φ fun _ => id) ?_
    rintro ⟨x, b⟩ ⟨a, ha, ne⟩
    obtain ⟨u, rfl⟩ : x ∈ Set.range φ := by_contra fun off => by simpa [src ⟨x, a⟩ off] using apart.1 _ ha
    exact ⟨⟨u, b⟩, ⟨a, ha, ne⟩, rfl⟩

/-- The basis states that the circuit reaches from `a` lie at distinct places. -/
theorem injOn_of_compiles (separates : Separates H) {D : ∀ x, Staged (A x) (B x)} (h : Compiles H p D lay lay') {x a}
    (start : (lay ⟨x, a⟩).isSome) (idles : H.Idles := by exact ⟨id⟩) :
    {b | (D x).mat b a ≠ 0}.InjOn fun b => lay' ⟨x, b⟩ := fun b hb b' hb' e =>
  have apart := Apart.of_compiles separates h (S := {⟨x, a⟩}) ⟨by simpa, Set.injOn_singleton ..⟩ idles
  sigma_mk_injective (@apart.2 ⟨x, b⟩ ⟨a, rfl, hb⟩ ⟨x, b'⟩ ⟨a, rfl, hb'⟩ e)

/-- Basis states that it reaches from two places, and that lie at one place, belong to the same circuit `D x`. -/
theorem eq_of_compiles (separates : Separates H) {D : ∀ x, Staged (A x) (B x)} (h : Compiles H p D lay lay')
    {a a' : Σ x, A x} {y y' b b'} (start : lay a = some y) (start' : lay a' = some y') (ne : y ≠ y')
    (hb : (D a.1).mat b a.2 ≠ 0) (hb' : (D a'.1).mat b' a'.2 ≠ 0) (same : lay' ⟨_, b⟩ = lay' ⟨_, b'⟩)
    (idles : H.Idles := by exact ⟨id⟩) : a.1 = a'.1 :=
  have apart := Apart.of_compiles separates h (S := {a, a'})
    ⟨by simp [start, start'], Set.injOn_pair.2 fun e => by simp [start, start', ne] at e⟩ idles
  (Sigma.mk.inj (@apart.2 ⟨_, b⟩ ⟨a.2, .inl rfl, hb⟩ ⟨_, b'⟩ ⟨a'.2, .inr rfl, hb'⟩ same)).1

end

private theorem separates_inOrder : Separates (Hardware.inOrder run bits T) := fun _ _ _ _ _ _ _ h =>
  ⟨h.1, fun x a ha b ne => Hardware.onward_inOrder.applies h x a b ne ha⟩

/-- `injOn_of_compiles` for a list of linear operations, with the amplitudes. -/
theorem exists_places [Inhabited Λ] (linear : ∀ g, IsLinearMap ℂ (run g)) {D : ∀ x, Staged (A x) (B x)}
    (h : Compiles (Hardware.inOrder run bits T) l D lay lay') {x a y} (start : lay ⟨x, a⟩ = some y) :
    ∃ (F : Finset (B x)) (z : B x → Λ), (∀ b, b ∈ F ↔ (D x).mat b a ≠ 0) ∧ Set.InjOn z F ∧
      (∀ b ∈ F, lay' ⟨x, b⟩ = some (z b)) ∧
      l.foldl (fun ψ g => run g ψ) (Pi.single y 1) = ∑ b ∈ F, (D x).mat b a • Pi.single (z b) 1 := by
  obtain ⟨F, z, supp, places, final⟩ := h.exists_sum linear start
  have mem b : b ∈ F.filter ((D x).mat · a ≠ 0) ↔ (D x).mat b a ≠ 0 :=
    Finset.mem_filter.trans (and_iff_right_of_imp (supp b))
  have placed b (hb : b ∈ F.filter ((D x).mat · a ≠ 0)) := places b (Finset.mem_filter.1 hb).1
  refine ⟨_, z, mem, fun b hb b' hb' e => ?_, placed,
    final.trans (Finset.sum_filter_of_ne fun _ _ => left_ne_zero_of_smul).symm⟩
  exact injOn_of_compiles separates_inOrder h (by simp [start]) ⟨id⟩ ((mem b).1 hb) ((mem b').1 hb')
    ((placed b hb).trans ((congrArg some e).trans (placed b' hb').symm))

/-- A basis state that occurs at the end lies at one of these places. -/
theorem exists_place_of_ne_zero [Inhabited Λ] (linear : ∀ g, IsLinearMap ℂ (run g)) {D : ∀ x, Staged (A x) (B x)}
    (h : Compiles (Hardware.inOrder run bits T) l D lay lay') {x a y z} (start : lay ⟨x, a⟩ = some y)
    (occurs : l.foldl (fun ψ g => run g ψ) (Pi.single y 1) z ≠ 0) : ∃ b, (D x).mat b a ≠ 0 ∧ z ∈ lay' ⟨x, b⟩ := by
  obtain ⟨F, w, mem, -, placed, state⟩ := exists_places linear h start
  obtain ⟨b, hb, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((Finset.sum_apply ..).symm.trans_ne ((congrFun state z).symm.trans_ne occurs))
  obtain rfl : z = w b := not_not.1 fun other => ne (by simp [other])
  exact ⟨b, (mem b).1 hb, placed b hb⟩

/-- Born's rule for basis states at distinct places. -/
private theorem normSq_sum_single {T : Type} {F : Finset T} {z : T → Λ} (inj : Set.InjOn z F) (c : T → ℂ) (u) :
    ‖(∑ t ∈ F, c t • Pi.single (z t) (1 : ℂ) :) u‖ ^ 2 = ∑ t ∈ F, if u = z t then ‖c t‖ ^ 2 else 0 := by
  by_cases occupied : ∃ t ∈ F, u = z t
  · obtain ⟨t, ht, rfl⟩ := occupied
    have other t' (ht' : t' ∈ F) (ne : t' ≠ t) : z t ≠ z t' := fun e => ne (inj ht' ht e.symm)
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem t ht fun t' ht' ne => by simp [other t' ht' ne],
      Finset.sum_eq_single_of_mem t ht fun t' ht' ne => by simp [other t' ht' ne]]
    simp
  · push Not at occupied
    simp +contextual [Finset.sum_apply, occupied]

open Classical in
/-- An output that is read off these places has the law of the circuit. -/
private theorem law_eq_sum [Fintype Λ] {Y : Type} {R : Trial Y} {μ : PMF Y} (law : R.HasLaw μ) {F : Finset R.T}
    {z : R.T → Λ} (mem : ∀ t, t ∈ F ↔ R.amp t ≠ 0) (inj : Set.InjOn z F) {out : Λ → Y}
    (reads : ∀ t ∈ F, out (z t) = R.out t) (v : Y) :
    μ v = .ofReal (∑ u with out u = v, ‖(∑ t ∈ F, R.amp t • Pi.single (z t) (1 : ℂ) :) u‖ ^ 2) := by
  simp only [normSq_sum_single inj]
  rw [Finset.sum_comm, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, law,
    tsum_eq_sum (s := F) fun t ht => by simp [not_not.1 (mt (mem t).2 ht)]]
  exact Finset.sum_congr rfl fun t ht => by simp [← reads t ht, eq_comm, apply_ite ENNReal.ofReal]

end

variable {G G' X : Type} [Gates G] [Gates G'] [Gates.Matrices G] [Gates.Matrices G'] {C : Common.QuantumCircuit G}

/-! ## Templates -/

open Classical in
/-- The output that is read off the qubits of a template has the law of the circuit that the template carries out. -/
theorem sum_prob_of_runs {Y : Type} {T : Common.Template G'} {out : List Bool → Y} {R : Trial Y} (h : T.Runs C out R)
    {μ : PMF Y} (law : R.HasLaw μ) (v : Y) :
    μ v = .ofReal (∑ y with out (.ofFn fun i : Fin T.qubits => y[i]) = v, T.prob C y) := by
  obtain ⟨lay, compiles, reads⟩ := h
  obtain ⟨F, z, mem, inj, placed, final⟩ :=
    exists_places (fun _ => (mulVecLin _).isLinear) compiles (x := ()) (a := ()) rfl
  simp only [mulVecLin_apply] at final
  have start : (fun p : BitVec T.qubits × (Fin T.registerCount → BitVec C.otherQubits) => if p = (0, 0) then 1 else 0) =
      (Pi.single (0, fun _ => 0) 1 : _ → ℂ) := funext fun p => (Pi.single_apply ..).symm
  rw [law_eq_sum law mem inj (out := fun p => out (.ofFn fun i : Fin T.qubits => p.1[i])) fun t ht =>
    reads t _ (placed t ht)]
  simp only [Common.Template.prob, Common.Template.final, start, final, Finset.sum_filter, Fintype.sum_prod_type,
    Finset.ite_sum_zero]
  rfl

section
variable {Y : Type} [Enc Y] {a o b : ℕ} {𝒰 : Common.Several a o G} {T : Common.Template G'}
  {which : Fin T.registerCount → ℕ} {input : X → Fin b → Bool} {R : X → Trial Y} {output : Y → List Bool}
  {out : BitVec T.qubits → Y} {x : X} {μ : PMF Y}

/-- The operator of a step of a template with copies of several circuits. -/
noncomputable abbrev stepOp (𝒰 : Common.Several a o G) (which : Fin T.registerCount → ℕ)
    (s : Common.Template.Step T.qubits T.registerCount G') :
    Matrix (BitVec T.qubits × (Fin T.registerCount → BitVec 𝒰.w)) (BitVec T.qubits × (Fin T.registerCount → BitVec 𝒰.w))
    ℂ :=
  s.matrix (𝒰.circuit (s.register.elim 0 which))

open Classical in
/-- What `out` reads behind the input has the law of the circuit. -/
theorem sum_normSq_of_yields (law : (R x).HasLaw μ) (reads : ∀ s, ∀ y ∈ μ.support,
      (∀ i < (output y).length, s.getLsbD (b + i) = (output y).getD i false) → out s = y) (v : Y)
    (h : Common.Template.Yields 𝒰 (Common.Template.hardwareOf G' T.qubits 𝒰 which) T.steps input R output) :
    μ v = .ofReal (∑ p with out p.1 = v, ‖T.steps.foldl (fun ψ s => stepOp 𝒰 which s *ᵥ ψ)
      (Pi.single (Common.word T.qubits (.ofFn (input x)), 0) 1) p‖ ^ 2) := by
  obtain ⟨lay, compiles, spelt, -⟩ := h
  obtain ⟨F, z, mem, inj, placed, final⟩ :=
    exists_places (fun _ => (mulVecLin _).isLinear) compiles (x := x) (a := ()) rfl
  simp only [mulVecLin_apply] at final
  exact final ▸ law_eq_sum law mem inj (fun t ht => reads _ _ (law.mem_support.2 ⟨t, (mem t).1 ht, rfl⟩)
    (spelt x t _ (placed t ht)).2) v

open Classical in
/-- CONSISTENCY of `Template.CarriesOut`, for a template with copies of several circuits: the same. -/
theorem sum_normSq_of_carriesOut (law : (R x).HasLaw μ) (reads : ∀ s, ∀ y ∈ μ.support,
      (∀ i < (output y).length, s.getLsbD (b + i) = (output y).getD i false) → out s = y) (v : Y)
    (h : T.CarriesOut 𝒰 which input R output) :
    μ v = .ofReal (∑ p with out p.1 = v, ‖T.steps.foldl (fun ψ s => stepOp 𝒰 which s *ᵥ ψ)
      (Pi.single (Common.word T.qubits (.ofFn (input x)), 0) 1) p‖ ^ 2) := sum_normSq_of_yields law reads v h.runs

end

/-! ## Written circuits -/

/-- `|x⟩|a⟩|0⟩ ↦ ∑ b, U_x(b, a) |x⟩|b⟩|0⟩`, a finite sum. -/
theorem applies_mulVec {A B : X → Type} {input : X → List Bool} {U : ∀ x, Staged (A x) (B x)} {src tgt}
    (h : C.AppliesOn input U src tgt) (x : X) (a : A x) :
    ∃ F : Finset (B x), (∀ b, (U x).mat b a ≠ 0 → b ∈ F ∧ (tgt x b).length ≤ C.outputQubits) ∧
      circuitOperator C.gates *ᵥ Pi.single (C.join (input x) (src x a) 0) 1 =
        ∑ b ∈ F, (U x).mat b a • Pi.single (C.join (input x) (tgt x b) 0) 1 := by
  obtain ⟨-, -, -, -, _, compiles, clean⟩ := h
  obtain ⟨F, z, mem, -, placed, final⟩ := exists_places (fun _ => (mulVecLin _).isLinear) compiles (a := a) rfl
  exact ⟨F, fun b ne => ⟨(mem b).2 ne, (clean x b _ (placed b ((mem b).2 ne))).1⟩, (foldl_op_mulVec ..).symm.trans
    (final.trans (Finset.sum_congr rfl fun b hb => by rw [(clean x b _ (placed b hb)).2]))⟩

variable {Y : X → Type} [∀ x, Enc (Y x)] {input : X → List Bool} {R : ∀ x, Trial (Y x)} {output : ∀ x, Y x → List Bool}

/-- The final state: the basis states of `R x` that occur lie at distinct words, with their amplitudes, and the output
register begins with the string for the output. -/
private theorem exists_words (h : C.CarriesOut input R output) (x : X) :
    ∃ (F : Finset (R x).T) (z : (R x).T → BitVec (C.inputQubits + C.outputQubits + C.otherQubits)),
      (∀ t, t ∈ F ↔ (R x).amp t ≠ 0) ∧
      Set.InjOn z F ∧
        (∀ t ∈ F, output x ((R x).out t) <+: .ofFn fun k : Fin C.outputQubits => (z t).getLsbD (C.inputQubits + k)) ∧
      circuitOperator C.gates *ᵥ Pi.single (C.join (input x) [] 0) 1 = ∑ t ∈ F, (R x).amp t • Pi.single (z t) 1 := by
  obtain ⟨-, -, _, compiles, reads, -⟩ := h
  obtain ⟨F, z, mem, inj, placed, final⟩ :=
    exists_places (fun _ => (mulVecLin _).isLinear) compiles.unmeasured (x := x) rfl
  refine ⟨F, z, mem, inj, fun t ht => ?_, (foldl_op_mulVec ..).symm.trans final⟩
  obtain ⟨y, u, begins, short, word⟩ := reads x t _ (placed t ht)
  refine begins.trans (List.prefix_iff_getElem.2 ⟨by simpa, fun i hi => ?_⟩)
  have lt : i < C.outputQubits := hi.trans_le short
  simp only [List.getElem_ofFn, word, getLsbD_join (C := C) _ _ _ (show C.inputQubits + i < _ by omega)]
  simp [lt, hi]

open Classical in
/-- What is read off all qubits after the gates has the law of `f` of the output, if the string for the output
determines it. -/
theorem sum_normSq_of_written (h : C.CarriesOut input R output) {x : X} {μ : PMF (Y x)} (law : (R x).HasLaw μ)
    {Z : Type} {f : Y x → Z} {read : BitVec (C.inputQubits + C.outputQubits + C.otherQubits) → Z}
      (reads : ∀ y ∈ μ.support,
        ∀ z, output x y <+: .ofFn (fun k : Fin C.outputQubits => z.getLsbD (C.inputQubits + k)) → read z = f y)
        (v : Z) :
    μ.map f v = .ofReal (∑ z with read z = v, ‖circuitOperator C.gates z (C.join (input x) [] 0)‖ ^ 2) := by
  obtain ⟨F, z, mem, inj, begins, run⟩ := exists_words h x
  have column u : circuitOperator C.gates u (C.join (input x) [] 0) =
      (∑ t ∈ F, (R x).amp t • Pi.single (z t) (1 : ℂ) :) u := by rw [← run, mulVec_single_one, col_apply]
  simp only [column]
  exact law_eq_sum (law.map f) mem inj
    (fun t ht => reads _ (law.mem_support.2 ⟨t, (mem t).1 ht, rfl⟩) _ (begins t ht)) v

/-- The content of the output register after a run of the written circuit and the output of `R x` have a joint law, in
which the register begins with the string for the output. -/
theorem exists_joint_law [Gates.Lawful G]
    (h : C.CarriesOut input R output) {x : X} {μ : PMF (Y x)} (law : (R x).HasLaw μ) :
    ∃ ν : PMF (Y x × (Fin C.outputQubits → Bool)), ν.map Prod.fst = μ ∧
      ν.map Prod.snd = C.law ((input x).getD · false) ∧ ∀ p ∈ ν.support, output x p.1 <+: .ofFn p.2 := by
  obtain ⟨F, z, mem, inj, begins, run⟩ := exists_words h x
  have total : ∑' t, ENNReal.ofReal (‖(R x).amp t‖ ^ 2) = 1 := by simpa using (law.tsum_mul 1).symm
  let born : PMF (R x).T := ⟨fun t => .ofReal (‖(R x).amp t‖ ^ 2), total ▸ ENNReal.summable.hasSum⟩
  let word t (k : Fin C.outputQubits) := (z t).getLsbD (C.inputQubits + k)
  have start : C.join (.ofFn fun i : Fin C.inputQubits => (input x).getD i false) [] 0 = C.join (input x) [] 0 :=
    BitVec.eq_of_getLsbD_eq fun i hi => by by_cases lt : i < C.inputQubits <;> simp [getLsbD_join _ _ _ hi, lt]
  have measured y :
      C.prob ((input x).getD · false) y = ∑ t ∈ F, if y = word t then ‖(R x).amp t‖ ^ 2 else 0 := by
    simp only [Common.QuantumCircuit.prob, start, List.sum_map_finsetSum,
      Common.QuantumCircuit.sum_branches h.1.measured]
    rw [← Common.QuantumCircuit.gates, run,
      sum_join y fun u => ‖(∑ t ∈ F, (R x).amp t • Pi.single (z t) (1 : ℂ) :) u‖ ^ 2]
    simp only [normSq_sum_single inj, Finset.ite_sum_zero, ← ite_and, and_comm]
    rw [Finset.sum_comm]
    simp [ite_and, word, funext_iff, eq_comm]
  have prob y : .ofReal (C.prob ((input x).getD · false) y) = born.map word y := by
    rw [measured, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, PMF.map_apply,
      tsum_eq_sum (s := F) fun t ht => by simp [born, DFunLike.coe, not_not.1 (mt (mem t).2 ht)]]
    exact Finset.sum_congr rfl fun t _ => by split <;> simp [born, DFunLike.coe]
  refine ⟨born.map fun t => ((R x).out t, word t), ?_, ?_, ?_⟩
  · exact (PMF.map_comp ..).trans (PMF.ext fun y => (PMF.map_apply ..).trans (law y).symm)
  · refine (PMF.map_comp ..).trans (PMF.eq_dite_ofFintype (fun y => ?_) _)
    exact (congrArg _ (prob y).symm).trans (ENNReal.toReal_ofReal (by rw [measured]; positivity))
  · rw [PMF.support_map]
    rintro _ ⟨t, ht, rfl⟩
    exact begins t ((mem t).2 fun zero => ht (by simp [born, zero, DFunLike.coe]))

/-- A property of the output of `R x` can be read off the output register with at least the same probability. -/
theorem pr_le_pr_law [Gates.Lawful G]
    (h : C.CarriesOut input R output) {x : X} {μ : PMF (Y x)} (law : (R x).HasLaw μ) (S : Set (Y x)) :
    μ.prob S ≤ (C.law ((input x).getD · false)).prob {y | ∃ v ∈ S, output x v <+: .ofFn y} := by
  obtain ⟨ν, rfl, register, begins⟩ := exists_joint_law h law
  rw [← register, PMF.pr_map, PMF.pr_map]
  exact PMF.pr_le_of_support fun p hp mem => ⟨p.1, mem, begins p hp⟩

/-- The tree that the output register spells has the law of the encoded output. -/
theorem pr_law_eq [Gates.Lawful G]
    (h : C.CarriesOut input R) {x : X} {μ : PMF (Y x)} (law : (R x).HasLaw μ) (S : Set BinaryTree) :
    (C.law ((input x).getD · false)).prob {y | ∃ v ∈ S, v.prefixCode <+: .ofFn y} = μ.prob (enc ⁻¹' S) := by
  obtain ⟨ν, rfl, register, begins⟩ := exists_joint_law h law
  rw [← register, PMF.pr_map, PMF.pr_map]
  exact PMF.pr_congr_support fun p hp =>
    ⟨fun ⟨v, mem, spelt⟩ => (BinaryTree.eq_of_prefixCode_prefix spelt (begins p hp) ▸ mem :), fun mem =>
      ⟨_, mem, begins p hp⟩⟩

end QL.Consistency
