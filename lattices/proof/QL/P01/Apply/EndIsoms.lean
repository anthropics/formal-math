/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.SharpEnds.Close
import QL.P01.Twostep.Correct
import QL.P01.LongCircuits.Bridge
import QL.Machine.Runs.Halting
import QL.P01.SharpEnds.Words
import QL.P01.TwostepSteps
import QL.P01.Apply.Trusted
import QL.Poly.Tactic.Reuse.Unpack
public import QLStatement.P01.Applications

/-! # Theorem 41.3 (b), Remark 41.7 and Theorem 31.7 (b) on the trusted machine -/

public section

namespace QL.Iso

open Matrix Alg QL.Pair QL.Long QL.Sharp
open scoped Function

/-- The steps of the two calls and of the loop over at most `n^(4 lg n + 2)` families are within `T_n(n, β)`. -/
theorem steps_families_le {n β C F : ℕ} (hn : 1 ≤ n) (le : n ≤ β) (hβ : 2 ≤ β)
    (families : (F : ℝ) = (n : ℝ) ^ (4 * Real.logb 2 n + 2)) :
    (front n n + (F + 1) * 1) * β ^ C ≤ T (C + 3) n n β := by
  have one : 1 ≤ front n n := T_zero n n ▸ one_le_T_zero
  have two : (2 : ℝ) ≤ β := mod_cast hβ
  have pos : (0 : ℝ) < n := mod_cast hn
  have lead : (F : ℝ) = n ^ 2 * front n n := by
    rw [families, front, ite_eq_right (by omega), Nat.cast_mul, ← sq, ← Real.rpow_natCast, ← Real.rpow_mul pos.le,
      ← Real.rpow_add pos]
    congr 1
    push_cast
    ring
  calc _ ≤ (front n n + (β ^ 2 * front n n + front n n) * 1) * β ^ C := by rw [lead]; gcongr
    _ = front n n * ((β ^ 2 + 2) * β ^ C) := by ring
    _ ≤ front n n * (β ^ 3 * β ^ C) := by gcongr; nlinarith
    _ = _ := by rw [T, ← pow_add, add_comm]

/-- The answer is a list of matrices. -/
abbrev listSig {Q : Type} (m : Q → ℕ) : Interface := ⟨Q, fun q => List (Matrix (Fin (m q)) (Fin (m q)) ℚ)⟩

variable {𝒞 : Circuits}

/-- The program for a task whose answer is the list of all isometries that are `wanted`. -/
theorem exists_isoms [Lagrange.Program] (h : 𝒞.Good) {Q : Type} {m : Q → ℕ} [InterfaceCode (listSig m)]
    {𝒯 : Task (listSig m)} {state : Q → Type} [∀ q, Enc (state q)]
    {ρ : Rounds _ state fun q => List (Matrix (Fin (m q)) (Fin (m q)) ℚ)}
    (solves : 𝒯.SolvesInRounds ρ (fun q => T 0 (m q) (m q) 1) (fun q => T 0 1 (m q) 1)
      (fun q => (2 * m q ^ 2) ^ (2 * (m q).log2)) 1 1)
    (join : ∀ q, ρ.join q = List.flatten) (quiet : ∀ q x j, (ρ.round q x j).Asks ⊤ ⊥)
    {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} {q : ι → Q}
    (hq : PolyT (.given x) fun i => InterfaceCode.q (S := listSig m) (q i)) (valid : ∀ i, 𝒯.Valid (q i))
    (hn : PolyU (.given x) fun i => m (q i)) (rank : ∀ i, 1 ≤ m (q i) ∧ m (q i) ≤ leafCount (x i))
    (families : ∀ i, (((2 * m (q i) ^ 2) ^ (2 * (m (q i)).log2) : ℕ) : ℝ) =
      (m (q i) : ℝ) ^ (4 * Real.logb 2 (m (q i)) + 2)) {u : ∀ i, Alg Five.circuitSig ((listSig m).Answer (q i))}
    (shown : ∀ i B l a, (ρ.alg (q i)).Shown (display B) l (some a) → ((u i).subst 𝒞.run).Shown (display B) l (some a))
    {wanted : ∀ i, Set (Matrix (Fin (m (q i))) (Fin (m (q i))) ℚ)}
    (ok : ∀ i l, 𝒯.Ok (q i) l → {g | g ∈ l} ⊆ wanted i) (good : ∀ i l, 𝒯.Good (q i) l → wanted i ⊆ {g | g ∈ l}) :
    ∃ᵈ (P : Source₂) (C₀ : ℕ), ∃ books, ∀ C ≥ C₀, ∀ i, ListsAll P.prog books (m (q i)) (x i) (u i)
      (T C (m (q i)) (m (q i))) (T C 1 (m (q i))) (𝒯.eps (q i)) (wanted i) := by
  obtain ⟨steps, space, le⟩ := gauges_front hn hn (fun i => ⟨(rank i).1, (rank i).1⟩)
    (same := Eq on fun i => m (q i)) fun _ _ e => congrArg₂ _ e e
  obtain ⟨P, C₀, books, H⟩ := h.solvesInQuietRounds (x := x) _ solves .now hq valid steps space (.one _) (.one _)
    (fun i => ⟨T_zero .. ▸ one_le_T_zero, le i, le_rfl⟩) (by poly) (w := fun _ => id) .var (output := fun _ => id)
    (fun _ _ => join _ ▸ List.flatMap_id) quiet shown
  refine ⟨P, C₀ + 3, books, fun C hC i => ?_⟩
  obtain ⟨C, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left ..).trans hC)
  exact Five.SolvesAs.solves <| (H C (by omega) i).mono
    (fun β hβ long => steps_families_le (rank i).1 ((rank i).2.trans long) (by omega) (families i))
    (fun β hβ => T_mono (C := C) (by omega) le_rfl le_rfl le_rfl (by omega)) (ok i)
    fun l both => (ok i l both.1).antisymm (good i l both.2)

/-- The rank is written in unary. -/
theorem FormQuery.m_le_leafCount (q : FormQuery) : q.m ≤ leafCount q :=
  (by simp [leafCount] : q.m ≤ leafCount (UnaryNumber.mk q.m)).trans (Nat.le_add_right ..)

/-! ## Theorem 41.3 (b) and Remark 41.7 -/

/-- Two integral lattices, and bases of the lattices `L` and `L'`. -/
private structure IsomInput where
  x : FormQuery
  B : Matrix (Fin x.m) (Fin x.m) ℚ
  G' : Matrix (Fin x.m) (Fin x.m) ℤ
  B' : Matrix (Fin x.m) (Fin x.m) ℚ
  valid : IsomQuery.Valid ⟨⟨x, rows B⟩, G', rows B'⟩

/-- Theorem 41.3 (b) on the trusted machine, where the steps add up to `T_n(n, β)`. -/
theorem exists_twIsometries [Lagrange.Program] (h : 𝒞.Good) :
    ∃ᵈ (P : Source₂) (C₀ : ℕ), ∀ C ≥ C₀, TwIsometries P.prog C := by
  have input := Poly.given (x := fun i : IsomInput => (i.x, i.B, i.G', i.B'))
  unpack input with hx hB hG' hB'
  have hn := FormQuery.polyU_m hx
  have zero := Poly.pi_zero (.fin hn) (.const (0 : ℚ))
  obtain ⟨P, C₀, books, H⟩ := exists_isoms h (solves_twIsoms h.solves_tw) (fun _ => rfl)
    (fun _ _ _ => IsomQuery.asks_retain) (q := fun i : IsomInput => ⟨⟨i.x, rows i.B⟩, i.G', rows i.B'⟩)
    (IsomQuery.poly_of (TwQuery.poly_of hx (.zspan_range zero hB.rows)) hG' (.zspan_range zero hB'.rows))
    (·.valid) hn (fun i => ⟨i.valid.pos, (FormQuery.m_le_leafCount _).trans (Nat.le_add_right ..)⟩)
    (fun i => i.valid.toTw.families i.valid.irr)
    (u := fun i => Five.calls.twIsoms _) (fun _ _ _ _ run => (Circuits.via_twIsoms _).trans (alg_twRounds _).symm ▸ run)
      (fun _ _ => id) fun _ _ => id
  exact ⟨P, C₀, fun C hC => ⟨books, fun x G' B B' hn over over' eps spans =>
    H C hC ⟨x, B, G', B', over.valid_isom over' hn eps spans⟩⟩⟩

/-- The lattice `½ (1 + J) X` is spanned by the columns of `½ (1 + J)`. -/
private theorem poly_halfTurn {Γ : Ctx} {n : Γ.ι → ℕ} {J : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} (hn : PolyU Γ n)
    (hJ : Poly Γ J) : Poly Γ fun i => halfTurn (J i) := by
  have columns i : Submodule.span ℤ (Set.range ((1 / 2 : ℚ) • (1 + J i))ᵀ) = halfTurn (J i) := by
    rw [halfTurn, isBasis_integerVectors.spannedLattice_eq.symm, Pair.act, Submodule.map_span, ← Set.range_comp]
    congr 2
    ext j k
    simp [one_apply, Pi.single_apply]
  exact (Poly.zspan_range (.pi_zero (.fin hn) (.const 0)) (Poly.rows (by poly))).congr columns

attribute [fields] encComplexQuery

/-- The task of Theorem 41.3 (b) for `L = ½ (1 + 𝖩₁) X₁` and `L' = ½ (1 + 𝖩₂) X₂`. -/
private def complexTask : Task (listSig fun q : ComplexQuery => q.m) where
  Valid q := q.call.Valid
  Ok q := twIsomTask.Ok q.call
  Good q := twIsomTask.Good q.call
  eps q := q.ε

/-- The two lattices are formed; then the rounds of Theorem 41.3 (b) follow. -/
private noncomputable def complexRounds (t : ∀ q, Alg runSig (twSig.Answer q)) :=
  (twRounds t).comap (X' := listSig fun q : ComplexQuery => q.m) (fun q => (halfTurn q.J, halfTurn q.J'))
    (fun q => .step [41, 7, 1] (halfTurn q.J, halfTurn q.J')) (fun _ => True) ComplexQuery.call (fun _ => none)
    fun _ l => l

private theorem shown_complexRounds {t} {q : ComplexQuery} {E : Type} {D : Display runSig E} {l a}
    (h : ((complexRounds t).alg q).Shown D l (some a)) :
    ((complexIsoms q).subst fun x => (twIsoms x).subst t).Shown D l (some a) := by
  obtain ⟨_, _, _, _, lattices, rfl, rfl, call⟩ := Rounds.shown_comap _ h
  obtain ⟨_, -, rfl⟩ := shown_map.1 lattices
  exact lattices.bind (alg_twRounds q.call ▸ call)

private theorem solves_complex [Lagrange.Program] (h : 𝒞.Good) :
    complexTask.SolvesInRounds (complexRounds 𝒞.tw) (fun q => T 0 q.m q.m 1) (fun q => T 0 1 q.m 1)
      (fun q => (2 * q.m ^ 2) ^ (2 * q.m.log2)) 1 1 := by
  have hq : Poly (.asked _ complexTask.Valid) fun q => (q.1 : ComplexQuery) := ⟨.inp, .sz⟩
  have form := ComplexQuery.poly_toFormQuery hq
  have hn := FormQuery.polyU_m form
  let known := (Ctx.asked _ complexTask.Valid).ext _ fun q => (· = (halfTurn q.1.J, halfTurn q.1.J'))
  have lattices : Poly known fun p => (halfTurn p.1.1.J, halfTurn p.1.1.J') := Poly.var.congr (·.2.2)
  have call : Poly known fun p => p.1.1.call :=
    IsomQuery.poly_of (TwQuery.poly_of form.weaken lattices.fst) (ComplexQuery.poly_G' hq).weaken lattices.snd
  exact (solves_twIsoms h.solves_tw).comap (T' := complexTask)
    (.step _ ((poly_halfTurn hn (ComplexQuery.poly_J hq)).mk (poly_halfTurn hn (ComplexQuery.poly_J' hq))))
    (fun _ => .step rfl) (.const True) call.weakenSub ((PolyT.const .nil).congr fun p => (p.2 trivial).elim)
    (fun _ v _ => v) (fun _ _ _ _ ok => ⟨ok, id⟩) (fun _ _ no => (no trivial).elim) fun _ v => ⟨v.eps.1.le, le_rfl⟩

/-- Remark 41.7 on the trusted machine. -/
theorem exists_complexIsometries [Lagrange.Program] (h : 𝒞.Good) :
    ∃ᵈ (P : Source₂) (C₀ : ℕ), ∀ C ≥ C₀, ComplexIsometries P.prog C := by
  have hq := Poly.given (x := fun q : {q : ComplexQuery // q.call.Valid} => q.1)
  obtain ⟨P, C₀, books, H⟩ := exists_isoms h (solves_complex h) (fun _ => rfl) (fun _ _ _ => IsomQuery.asks_retain)
    hq (·.2) (FormQuery.polyU_m (ComplexQuery.poly_toFormQuery hq))
    (fun q => ⟨q.2.pos, (FormQuery.m_le_leafCount _).trans (Nat.le_add_right ..)⟩) (fun q => q.2.toTw.families q.2.irr)
    (u := fun q => (complexIsoms q.1).subst Five.calls.twIsoms)
    (fun _ _ _ _ run => (Circuits.via_twIsoms.subst _).symm ▸ shown_complexRounds run) (fun _ _ => id) fun _ _ => id
  exact ⟨P, C₀, fun C hC => ⟨books, fun _ x hl eps _ _ iso eJ iso' eJ' =>
    (Pair.bwodd hl iso eJ iso' eJ' eps).imp_left fun valid => H C hC ⟨x, valid⟩⟩⟩

/-! ## Theorem 31.7 (b) -/

/-- Theorem 31.7 (b) on the trusted machine, where the steps add up to `T_n(n, β)`. -/
theorem exists_allIsometries [Lagrange.Program] (h : 𝒞.Good) :
    ∃ᵈ (P : Source₂) (C₀ : ℕ), ∀ C ≥ C₀, AllIsometries P.prog C := by
  let ι := {q : TwoQuery // q.Valid}
  have input := Poly.given (x := fun q : ι => (q.1.G, q.1.G', q.1.ε))
  have hq : Poly (.given _) fun q : ι => q.1 := TwoQuery.poly_of
    (FormQuery.poly_of input.fst.enum_of_matrix.un input.fst input.snd.snd) input.snd.fst.enum_of_matrix.un
    input.snd.fst
  obtain ⟨P, C₀, books, H⟩ := exists_isoms h (solves_oshIsoms h.solves_tw) (fun _ => rfl)
    (fun _ _ _ => IsomQuery.asks_retain) hq (·.2) (FormQuery.polyU_m (TwoQuery.poly_toFormQuery hq))
    (fun q => ⟨q.2.pos, (rows_le_leafCount q.1.G).trans (Nat.le_add_right ..)⟩)
    (fun q => (valid_osh ⟨q.2.toValid, q.2.two⟩).families q.2.irr)
    (u := fun q => Five.calls.oshIsoms q.1) (fun _ _ _ _ run => (Circuits.via_oshIsoms _).symm ▸ shown_oshRounds run)
    (fun _ _ => id) fun _ _ => id
  exact ⟨P, C₀, fun C hC => ⟨books, fun q hn form posDef eps spans =>
    H C hC ⟨q, ⟨one_le_two.trans hn, form, eps⟩, hn, spans, posDef⟩⟩⟩

end QL.Iso
