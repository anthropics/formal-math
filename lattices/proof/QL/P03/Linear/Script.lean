/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Linear.Lin
public import QL.Run.Long.Library.Steady
import QL.Close.Memory.Plug
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Cases
import QL.Num.Logs.Basic

/-! # Texts that write circuits and call a given program -/

public section

namespace QL.P03

open QL.Common Alg Tape

variable {G : Type} [Gates G] [Enc G]

/-! ## Given programs -/

/-- What a given program with inputs in `X` writes, into a given number of words: values, permitted calls, times. -/
structure Given (G : Type) [Gates G] (X : Type) : Type where
  F : X × UnaryNumber → QuantumCircuit G
  ok : X × UnaryNumber → Prop
  w : X → ℕ

/-- The program `A` behaves as `g` says. -/
@[expose] def Given.Spec {X : Type} [Enc X] (g : Given G X) (A : Crypto.Prog Empty Empty) : Prop :=
  ∀ q, g.ok q → DeterministicTime A q.1 (g.w q.1) fun U => U = g.F q ∧ bitSize U < 64 * q.2.n

variable (G) in
/-- No program is given. -/
@[expose] def Given.none : Given G Bool := ⟨fun _ => ⟨0, 0, 0, []⟩, fun _ => False, fun _ => 0⟩

theorem Given.spec_none : (Given.none G).Spec .nil := fun _ h => h.elim

section
variable {X : Type} [Enc X] (g : Bool → Given G X) (C len : ℕ)

/-- The input names one of two programs; `C` and `len` bound the time for the choice. -/
@[expose]
def Given.either : Given G (Bool × X × UnaryNumber) :=
  ⟨fun q => (g q.1.1).F q.1.2, fun q => (g q.1.1).ok q.1.2 ∧ q.2 = q.1.2.2,
  fun z => (2 * (g z.1).w z.2.1 + bitSize z + len + 1) * 2 ^ C⟩

/-- One program serves the calls of both. -/
theorem exists_spec_either [Enc.Injective G] : ∃ᵈ (s : Tape.Source) (C : ℕ),
    Switches G X s.either ∧ ∀ (g : Bool → Given G X) (A : Bool → Crypto.Prog Empty Empty),
    (∀ k, (g k).Spec (A k)) → (Given.either g C ((A false).length + (A true).length)).Spec (s.either A) := by
  obtain ⟨s, C, H⟩ := exists_either (α := X) (β := QuantumCircuit G)
  refine ⟨s, C, fun A k => ⟨s.plugged_either A k, fun q T ok run => ⟨_, H A (k, q) T T ok run⟩⟩,
    fun g A spec ⟨z, n⟩ ⟨ok, e⟩ => ?_⟩
  obtain rfl : n = z.2.2 := e
  have run := H A z _ _ _ ((spec z.1 z.2 ok).mono le_rfl le_rfl fun _ h => ⟨h, h.2⟩)
  rwa [← two_mul, add_assoc _ (A false).length] at run

end

/-! ## Texts -/

variable {X : Type} [Enc X] {g : Given G X} {Γ Δ : Ctx} {W : Δ.ι → List BinaryTree} {T : Δ.ι → ℕ}
  {α β : Δ.ι → Type} [∀ j, Enc (α j)] [∀ j, Enc (β j)] {a : ∀ j, α j} {b : ∀ j, β j}

/-- The answers of the given program. -/
abbrev Given.ans (g : Given G X) : AllowedAnswers (callSig X G) := AllowedAnswers.add ⊤ fun q U => U = g.F q

variable (g) in
/-- The text `t j` is carried out in time `(T j + 1) · poly`, the calls included, and its output is `a j`. -/
@[expose] def Acted (Δ : Ctx) (W : Δ.ι → List BinaryTree) (T : Δ.ι → ℕ) {α : Δ.ι → Type} [∀ j, Enc (α j)]
    (t : ∀ j, Alg (callSig X G) (α j)) (a : ∀ j, α j) : Prop :=
  ∃ c, Fit Δ (fun j => T j) c ∧ Steady Δ W T (fun _ => ⊤) (fun _ => g.ans) (fun _ => Sum.elim ⊥ g.ok)
    (fun _ => Sum.elim 0 fun q => g.w q.1) t a c

namespace Acted

variable {t : ∀ j, Alg (callSig X G) (α j)} {k : ∀ j, α j → Alg (callSig X G) (β j)}

theorem congr {t' a'} (h : Acted g Δ W T t a) (e : ∀ j, t j = t' j) (e' : ∀ j, a j = a' j) : Acted g Δ W T t' a' :=
  funext e ▸ funext e' ▸ h

theorem fit (h : Acted g Δ W T t a) : Fit Δ (fun j => T j) fun j => leafCount (a j) :=
  have ⟨_, _, run⟩ := h
  run.size

theorem pure (h : Lng Δ W T (fun _ => ⊤) a) : Acted g Δ W T (fun j => .pure (a j)) a :=
  ⟨_, .const 0, .long h⟩

theorem step (line : List ℕ) (h : Lng Δ W T (fun _ => ⊤) a) : Acted g Δ W T (fun j => .step line (a j)) a :=
  ⟨_, .const 0, .stepLong h⟩

/-- A call of the given program. -/
theorem call {q : Δ.ι → X × UnaryNumber} (hq : Lng Δ W T (fun _ => ⊤) q) (ok : ∀ j, g.ok (q j))
    (size : Fit Δ (fun j => T j) fun j => leafCount (g.F (q j))) (time : Fit Δ (fun j => T j) fun j => g.w (q j).1) :
    Acted g Δ W T (α := fun _ => QuantumCircuit G) (fun j => ask (S := callSig X G) (.inr (q j))) fun j => g.F (q j) :=
  ⟨_, time, .call (S := fun _ => noInterface) (A := fun _ _ => QuantumCircuit G) hq ok (fun _ _ => .rfl) size .top⟩

theorem bind (h : Acted g Δ W T t a) (h' : Lng Δ (fun j => enc (a j) :: W j) T (fun _ => ⊤) a →
    Acted g Δ (fun j => enc (a j) :: W j) T (fun j => k j (a j)) b) :
    Acted g Δ W T (fun j => (t j).bind (k j)) b :=
  have ⟨_, time', rest⟩ := h' (.var h.fit .top)
  have ⟨_, time, first⟩ := h
  ⟨_, time.add time', first.bind fun _ => rest⟩

/-- What holds when the short object `a` is known, with the weight of the calls as a function of the situation. -/
private theorem known {t : ∀ j, Alg (callSig X G) (β j)} (small : PBd Δ fun j => leafCount (a j))
    (h : Acted g (Δ.ext α fun j x => x = a j) (fun p => W p.1) (fun p => T p.1) (fun p => t p.1) fun p => b p.1) :
    ∃ c, Fit Δ (fun j => T j) c ∧ Steady (Δ.ext α fun j x => x = a j) (fun p => W p.1) (fun p => T p.1) (fun _ => ⊤)
      (fun _ => g.ans) (fun _ => Sum.elim ⊥ g.ok) (fun _ => Sum.elim 0 fun q => g.w q.1) (fun p => t p.1)
      (fun p => b p.1) fun p => c p.1 :=
  have ⟨_, time, run⟩ := h
  ⟨_, time.inst (.of_leafCount small) (a := a) fun _ => rfl, run.light fun ⟨_, _, rfl⟩ => le_rfl⟩

/-- A short output is handed to the small machine. -/
theorem bindSmall (h : Acted g Δ W T t a) (small : PBd Δ fun j => leafCount (a j))
    (h' : Poly (Δ.ext α fun j x => x = a j) (fun p => a p.1) → Acted g (Δ.ext α fun j x => x = a j) (fun p => W p.1)
      (fun p => T p.1) (fun p => k p.1 (a p.1)) fun p => b p.1) : Acted g Δ W T (fun j => (t j).bind (k j)) b :=
  have ⟨_, time', rest⟩ := known (t := fun j => k j (a j)) small (h' (Poly.var.congr (·.2.2)))
  have ⟨_, time, first⟩ := h
  ⟨_, time.add time', first.bindSmall small fun _ => rest⟩

/-- A short object is computed from long ones and handed to the small machine. -/
theorem load {t : ∀ j, Alg (callSig X G) (β j)} (ha : Lng Δ W T (fun _ => ⊤) a) (small : PBd Δ fun j => leafCount (a j))
    (h : Acted g (Δ.ext α fun j x => x = a j) (fun p => W p.1) (fun p => T p.1) (fun p => t p.1) fun p => b p.1) :
    Acted g Δ W T t b :=
  have ⟨_, time, run⟩ := known small h
  ⟨_, time, .given ⟨ha, small⟩ fun _ => run⟩

theorem dite {R : Δ.ι → Prop} [∀ j, Decidable (R j)] {u : ∀ j, R j → Alg (callSig X G) (α j)}
    {u' : ∀ j, ¬R j → Alg (callSig X G) (α j)} {x : ∀ j, R j → α j} {x' : ∀ j, ¬R j → α j} (hR : Poly Δ R)
    (h : Acted g (Δ.sub R) (fun p => W p.1) (fun p => T p.1) (fun p => u p.1 p.2) fun p => x p.1 p.2)
    (h' : Acted g (Δ.sub fun j => ¬R j) (fun p => W p.1) (fun p => T p.1) (fun p => u' p.1 p.2) fun p => x' p.1 p.2) :
    Acted g Δ W T (fun j => dite (R j) (u j) (u' j)) fun j => dite (R j) (x j) (x' j) :=
  have ⟨c, time, yes⟩ := h
  have ⟨c', time', no⟩ := h'
  ⟨fun j => if e : R j then c ⟨j, e⟩ else c' ⟨j, e⟩, .cases (fun j => em (R j))
    (time.of_le fun p => (dite_eq_left p.2).le) (time'.of_le fun p => (dite_eq_right p.2).le), .dite hR
    ((yes.congr fun p => (dite_eq_left p.2).symm).light fun p => by simp [p.2])
    ((no.congr fun p => (dite_eq_right p.2).symm).light fun p => by simp [p.2])⟩

/-- In polynomial time: the output of the first text is known to the second. -/
theorem first (h : Acted g Δ W (fun _ => 0) t a) (h' : Poly (Δ.ext α fun j x => x = a j) (fun p => a p.1) →
    Acted g (Δ.ext α fun j x => x = a j) (fun p => W p.1) (fun _ => 0) (fun p => k p.1 (a p.1)) fun p => b p.1) :
    Acted g Δ W (fun _ => 0) (fun j => (t j).bind (k j)) b :=
  h.bindSmall (h.fit.bd (.const 0)) h'

/-- In polynomial time: a loop with short states. The times of the calls in the rounds add up. -/
theorem forEach {l : ∀ j, List (α j)} {f : ∀ j, α j → β j → Alg (callSig X G) (β j)} {v : ∀ j, β j → α j → β j}
    (hl : Poly Δ l) (hb : Poly Δ b) (small : Small Δ β fun j y => ∃ u, u <+: l j ∧ y = u.foldl (v j) (b j))
    (h : Acted g (Δ.ext (fun j => α j × β j) fun j q => ∃ u r, l j = u ++ q.1 :: r ∧ q.2 = u.foldl (v j) (b j))
      (fun p => W p.1) (fun _ => 0) (fun p => f p.1 p.2.1.1 p.2.1.2) fun p => v p.1 p.2.1.2 p.2.1.1) :
    Acted g Δ W (fun _ => 0) (fun j => Alg.forEach (l j) (b j) (f j)) fun j => (l j).foldl (v j) (b j) := by
  obtain ⟨c, time, round⟩ := h
  have pairs := ((Small.mem hl).prod small).mono
    (P' := fun j q => ∃ u r, l j = u ++ q.1 :: r ∧ q.2 = u.foldl (v j) (b j))
    fun _ _ ⟨u, r, e, state⟩ => ⟨by simp [e], u, ⟨_, e.symm⟩, state⟩
  obtain ⟨m, hm, le⟩ := (time.bd (.const 0)).of_ext pairs
  refine ⟨_, .of_bd (hl.un_length.bd.mul hm), .light (.forEach' (D := fun _ _ => 0) (d := fun j _ _ => m j)
    (.of_poly hl) hb small (round.light fun p => le _ _ p.2.2) (.of_bd ((PBd.const 0).of_le ?_))) ?_⟩ <;> simp

variable {ι : Type} {ξ η ζ : ι → Type} [∀ i, Enc (ξ i)] [∀ i, Enc (η i)] [∀ i, Enc (ζ i)] {x : ∀ i, ξ i} {y : ∀ i, η i}
  {f : ∀ i, ζ i} {u : ∀ i, Alg (callSig X G) (ζ i)} {A : Crypto.Prog Empty Empty} [Enc.Injective G]

/-- CLOSING: a program that calls `A`, executes the text and takes time and memory `(T + 1) · poly(sz)`. Its text does
not depend on `A`; the length of `A` enters the exponent. -/
theorem exists_dtime_fit {sz T : ι → ℕ} (h : Acted g (bare sz) (fun i => [enc (x i)]) T u f)
    (input : Fit (bare sz) (fun i => T i) fun i => leafCount (x i)) (hA : g.Spec A) : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i,
      let N := (T i + 1) * (sz i + 2) ^ (C * (A.length.size + 1))
      DeterministicTime (s.detWith A) (x i) N (· = f i) ∧ Enacts (s.detWith A) A (x i) (u i) := by
  obtain ⟨c, hc, paced, yields⟩ := h
  obtain ⟨s, C, H⟩ := paced.exists_detHost_total (α' := fun _ => X) (β' := fun _ => QuantumCircuit G) input
  obtain ⟨D, hD⟩ := (((Fit.refl.add hc).add hc).succ.mul_right ((PBd.sz.add (.const 2)).pow C)).exists_pow
  refine ⟨s, D + 1, fun i => ?_⟩
  have calls : (u i).total g.ans (callTime g.w) ≤ c i := (yields i).total
  obtain ⟨run, shown⟩ := H A i (c i) (c i) g.w (fun q asked => (hA q ((yields i).asks _ asked)).mono le_rfl
    (Nat.cast_le.2 (Nat.cast_le.1 ((asked.le_total (p := callTime g.w)).trans calls))) fun _ h => h) calls
  have host : T i + c i + c i + A.length + 1 ≤ (T i + c i + c i + 1) * 2 ^ A.length.size := by
    nlinarith [A.length.lt_size_self, Nat.zero_le ((T i + c i + c i) * A.length)]
  have bound : (T i + c i + c i + A.length + 1) * (sz i + 2) ^ C ≤
      (T i + 1) * (sz i + 2) ^ ((D + 1) * (A.length.size + 1)) := by
    logs [show (T i + c i + c i + 1) * (sz i + 2) ^ C ≤ (T i + 1) * (sz i + 2) ^ D from hD i]
  exact ⟨run.mono (Nat.cast_le.2 (le_trans (Nat.mul_le_mul_right _ (by omega)) bound)) (Nat.cast_le.2 bound)
    (yields i).sure, shown⟩

/-- The case of time and memory `(|x| + 1) (|y| + lg |x| + 2)^C`. -/
theorem exists_dtime (h : Acted g (.near x y) (fun i => [enc (x i)]) (fun i => leafCount (x i)) u f) (hA : g.Spec A) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i,
      let N := (bitSize (x i) + 1) * (leafCount (y i) + (bitSize (x i)).log2 + 2) ^ (C * (A.length.size + 1))
      DeterministicTime (s.detWith A) (x i) N (· = f i) ∧ Enacts (s.detWith A) A (x i) (u i) := by
  obtain ⟨s, C, run⟩ := h.exists_dtime_fit .refl hA
  refine ⟨s, C, fun i => (run i).imp_left fun time => ?_⟩
  have short : leafCount (x i) ≤ bitSize (x i) := leafCount_le_length_bitsOf _
  refine time.mono (Nat.cast_le.2 ?_) (Nat.cast_le.2 ?_) fun _ => id <;> gcongr

/-- CLOSING: a quantum program that executes the text in time polynomial in `sz`, calling `A`, and runs a given quantum
algorithm on `z`, which is computed from the input and the output. -/
theorem exists_qtime {sz : ι → ℕ} {δ : ι → Type} [∀ i, Enc (δ i)] [∀ i, Enc.Injective (δ i)] [∀ i, Enc.Injective (η i)]
    (h : Acted g (shown x sz) (fun _ => []) (fun _ => 0) u f)
    (hx : PBd (bare sz) fun i => leafCount (x i)) (hsz : PolyU (shown x sz) sz) (hA : g.Spec A)
    {z : ∀ i, ζ i → η i} (inj : ∀ i, (z i).Injective)
    (hz : ∀ {Δ : Ctx} {φ : Δ.ι → ι}, PolyU Δ (sz <| φ ·) → (Poly Δ fun j => (x (φ j), f (φ j))) →
      Poly Δ fun j => z (φ j) (f (φ j))) :
    ∃ᵈ (s : Tape.Source × Tape.Source) (C : ℕ), ∀ (P : PolyQuantumProgram) i (good : δ i → Prop) (p : ℝ),
      (P.Returns 0 (z i (f i)) fun μ => p ≤ μ.prob {o | ∃ y ∈ o, good y}) →
      QuantumTime (s.1.onQ (s.2.detWith A) P) (x i)
      ((sz i + 2) ^ (C * (P.timeExponent + P.widthExponent + 1) * (A.length.size + 1)) : ℕ)
        good p ∧ HandsOver (s.1.onQ (s.2.detWith A) P) (x i) P (z i (f i)) (δ i)
        (shownWith A (u i) · (some (f i))) := by
  have input : Poly (shown x sz) x := ⟨.inp, hx⟩
  have handed := hz (Δ := (shown x sz).ext ζ fun i y => y = f i) hsz.weaken (input.weaken.mk (Poly.var.congr (·.2.2)))
  obtain ⟨m, hm, size⟩ := handed.leafCount.of_ext (.of_leafCount (h.fit.bd (.const 0)))
  obtain ⟨d, le⟩ := hm.exists_le
  obtain ⟨_, ⟨_, hK, cost⟩, paced, yields⟩ := h.first (k := fun i y => .pure (z i y)) (b := fun i => z i (f i))
    fun known => .pure (.small (hz hsz.weaken (input.weaken.mk known)))
  obtain ⟨w, c, run⟩ := exists_dtime_fit (g := g) ⟨_, ⟨_, hK, cost⟩, paced.of_shown hx, yields⟩ (.of_bd hx) hA
  obtain ⟨s, C, hands⟩ := ((hsz.un_add (.un_const 2)).un_pow d).exists_qtime_on (β := δ) (f := fun i => z i (f i)) hx
    fun i => (size i _ rfl).trans (le i)
  refine ⟨(s, w), C + c, fun P i good p returns => ?_⟩
  obtain ⟨time, shows⟩ := hands _ (c * (A.length.size + 1)) P i good p _ (by simpa using (run i).1) returns
  have exponent : (C + c * (A.length.size + 1)) * (P.timeExponent + P.widthExponent + 1) ≤
      (C + c) * (P.timeExponent + P.widthExponent + 1) * (A.length.size + 1) := by
    rw [mul_right_comm]
    gcongr
    nlinarith
  refine ⟨time.mono (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) exponent)) (fun _ => id) le_rfl,
    shows _ _ (run i).2 fun l l' seen events => ?_⟩
  obtain ⟨_, seen, same⟩ := shown_map.1 seen
  obtain rfl := inj i same
  refine Behavior.ByEvents.shown ?_ _ _ _ seen events
  rintro (q | q)
  · exact q.elim
  · exact .once fun _ _ _ ⟨classical, O, T, m, r, mem, halted, spelt, calls⟩ e =>
      ⟨classical, O, T, m, r, mem, halted, spelt, e.trans calls⟩

end Acted

variable {P Q R P' Q' : Γ.ι → QuantumCircuit G → Prop} {t t' : Γ.ι → QuantumCircuit G →
  Alg (callSig X G) (QuantumCircuit G)} {U U' : Γ.ι → QuantumCircuit G → QuantumCircuit G}

variable (g) in
/-- From a circuit `V` with `Pre` the text `t i V` computes, in quasi-linear time, a circuit with `Post` that has at
most `poly · (1 + |V|)` gates. -/
structure Draft (Γ : Ctx) (Pre Post : Γ.ι → QuantumCircuit G → Prop) (t : Γ.ι → QuantumCircuit G →
    Alg (callSig X G) (QuantumCircuit G))
    (U : Γ.ι → QuantumCircuit G → QuantumCircuit G) : Prop extends Grows Γ Pre Post U where
  acts : ∀ ⦃Δ : Ctx⦄ ⦃W : Δ.ι → List BinaryTree⦄ ⦃T : Δ.ι → ℕ⦄ ⦃φ : Δ.ι → Γ.ι⦄ ⦃V : Δ.ι → QuantumCircuit G⦄, Δ.Le Γ φ →
    (PBd Δ fun j => (T j).log2) → (∀ j, Pre (φ j) (V j)) → Lng Δ W T (fun _ => ⊤) V →
      Acted g Δ W T (fun j => t (φ j) (V j)) fun j => U (φ j) (V j)

namespace Draft

/-- A line that writes a circuit without calls. -/
theorem step (line : List ℕ) (h : Lin Γ P Q U) : Draft g Γ P Q (fun i V => .step line (U i V)) U :=
  ⟨h.toGrows, fun _ _ _ _ _ hφ lg pre hV => .step line (h.quick hφ lg pre hV)⟩

/-- A circuit is written without calls and without a record. -/
theorem pure (h : Lin Γ P Q U) : Draft g Γ P Q (fun i V => .pure (U i V)) U :=
  ⟨h.toGrows, fun _ _ _ _ _ hφ lg pre hV => .pure (h.quick hφ lg pre hV)⟩

theorem bind (h : Draft g Γ P Q t U) (h' : Draft g Γ Q R t' U') :
    Draft g Γ P R (fun i V => (t i V).bind (t' i)) fun i V => U' i (U i V) :=
  ⟨h.toGrows.comp h'.toGrows, fun _ _ _ φ _ hφ lg pre hV =>
    (h.acts hφ lg pre hV).bind (k := fun j => t' (φ j)) (h'.acts hφ lg fun j => h.post _ _ (pre j))⟩

/-- Other parameters, a stronger hypothesis, a weaker conclusion. -/
theorem le {P Q : Δ.ι → QuantumCircuit G → Prop} {t U} (h : Draft g Δ P Q t U) {φ : Γ.ι → Δ.ι} (hφ : Γ.Le Δ φ)
    (pre : ∀ i V, P' i V → P (φ i) V) (post : ∀ i V, Q (φ i) V → Q' i V) :
    Draft g Γ P' Q' (fun i => t (φ i)) fun i => U (φ i) :=
  ⟨h.toGrows.le hφ pre post, fun _ _ _ _ _ hψ lg hV => h.acts (hψ.trans hφ) lg fun j => pre _ _ (hV j)⟩

theorem mono (h : Draft g Γ P Q t U) (pre : ∀ i V, P' i V → P i V) (post : ∀ i V, Q i V → Q' i V) :
    Draft g Γ P' Q' t U := h.le .refl pre post

/-- A line that computes numbers from the parameters; what follows reads them from the record. -/
theorem known {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {p : ∀ i, γ i}
    {k : ∀ i, γ i → QuantumCircuit G → Alg (callSig X G) (QuantumCircuit G)} (line : List ℕ) (hp : Poly Γ p)
    (h : Poly (Γ.ext γ fun i x => x = p i) (fun z => p z.1) → Draft g (Γ.ext γ fun i x => x = p i) (fun z => P z.1)
      (fun z => Q z.1) (fun z => k z.1 (p z.1)) fun z => U z.1) :
    Draft g Γ P Q (fun i V => (Alg.step line (p i)).bind (k i · V)) U := by
  have rest := h (Poly.var.congr (·.2.2))
  obtain ⟨_, hm, gates⟩ := rest.gates
  obtain ⟨m, hm', le⟩ := hm.of_ext hp.small
  exact ⟨⟨⟨m, hm', fun i V hV => (gates ⟨i, p i, rfl⟩ V hV).trans (Nat.mul_le_mul_right _ (le ..))⟩,
    fun i => rest.post ⟨i, p i, rfl⟩⟩, fun Δ W T φ V hφ lg pre hV =>
      (Acted.step line (.small (hp.le hφ))).bindSmall (k := fun j x => k (φ j) x (V j)) (hp.le hφ).2 fun known =>
        rest.acts (hφ.ext.cut known fun _ => rfl) lg.weaken (fun z => pre z.1) hV.weaken⟩

/-- A case distinction on the parameter. -/
theorem dite {T : Γ.ι → Prop} [∀ i, Decidable (T i)] (hT : Poly Γ T) {t U t' U'}
    (h : Draft g (Γ.sub T) (fun p => P p.1) (fun p => Q p.1) t U)
    (h' : Draft g (Γ.sub fun i => ¬T i) (fun p => P p.1) (fun p => Q p.1) t' U') :
    Draft g Γ P Q (fun i V => if e : T i then t ⟨i, e⟩ V else t' ⟨i, e⟩ V)
      fun i V => if e : T i then U ⟨i, e⟩ V else U' ⟨i, e⟩ V where
  gates := by
    obtain ⟨m, hm, le⟩ := h.gates
    obtain ⟨m', hm', le'⟩ := h'.gates
    refine ⟨_, hm.of_sub.max hm'.of_sub, fun i V hV => ?_⟩
    by_cases e : T i
    · rw [dite_eq_left e]
      simpa [e] using le ⟨i, e⟩ V hV
    · rw [dite_eq_right e]
      simpa [e] using le' ⟨i, e⟩ V hV
  post i V hV := by
    split
    exacts [h.post ⟨i, ‹_›⟩ V hV, h'.post ⟨i, ‹_›⟩ V hV]
  acts _ _ _ _ _ hφ lg pre hV := .dite (hT.le hφ)
    (h.acts (hφ.sub.toSub fun p => p.2) lg.weakenSub (fun _ => pre _) hV.weakenSub)
    (h'.acts (hφ.sub.toSub fun p => p.2) lg.weakenSub (fun _ => pre _) hV.weakenSub)

end Draft

/-- The calls that `g` describes can be made; `e q` is the query. -/
@[expose] def Passes {X' : Type} [Enc X'] (g' : Given G X') (g : Given G X) (e : X × UnaryNumber → X' × UnaryNumber) :
    Prop :=
  ∀ (Δ : Ctx) (W : Δ.ι → List BinaryTree) (T : Δ.ι → ℕ) (q : Δ.ι → X × UnaryNumber),
    Lng Δ W T (fun _ => ⊤) q → (∀ j, g.ok (q j)) → (Fit Δ (fun j => T j) fun j => leafCount (g.F (q j))) →
    (Fit Δ (fun j => T j) fun j => g.w (q j).1) →
      Acted g' Δ W T (α := fun _ => QuantumCircuit G) (fun j => ask (S := callSig X' G) (.inr (e (q j)))) fun j =>
        g.F (q j)

theorem Passes.refl : Passes g g id := fun _ _ _ _ => Acted.call

theorem passes_either (g : Bool → Given G X) (C len : ℕ) (k : Bool) :
    Passes (.either g C len) (g k) fun q => ((k, q), q.2) := by
  intro Δ W T q hq ok size time
  have named := (Lng.const k).mk hq
  exact .call (named.mk hq.snd) (fun j => ⟨ok j, rfl⟩) size
    ((((time.mul (.const 2)).add named.size.bitSize).add (.const _)).succ.mul_right (.const _))

end QL.P03
