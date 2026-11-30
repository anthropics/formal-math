/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Apply.Solves
import QL.Quantum.Long.Closings.Slow
import QL.P01.SharpEnds.Close
import QL.Machine.Runs.Halting
import QL.P01.Apply.Trusted
public import QL.Quantum.Long.Closings.Chain
public import QL.Quantum.Long.Closings.Opens
import QL.Num.Logs.Basic

/-! # Corollary 42.6 (a) on the trusted machine -/

public section

namespace QL.Iso

open Matrix Alg Real QL.Pair QL.Codes QL.Long QL.Sharp
open scoped Function

/-! ## The time of Babai's algorithm -/

section
variable {n : ℕ}

/-- Its powers are quasi-polynomial; here `136 = 4 * 34` and `4096 * 3 ^ 6 ≤ 2 ^ 22`. -/
private theorem babaiTime_pow_le {β : ℝ} (hn : 1 ≤ n) (hβ : 2 ^ 4 ≤ β) (D : ℕ) :
    (babaiTime n : ℝ) ^ D ≤ 2 ^ logb 2 (2 * n) ^ (D + 29) * β ^ (34 * D) := by
  have main : ((4096 * n.log2 * Crypto.bitLen (n * 2 * (n * 2)) ^ 6 * D : ℕ) : ℝ) ≤ logb 2 (2 * n) ^ (D + 29) := by
    obtain rfl | two := hn.eq_or_lt
    · simp [Nat.log2_eq_log_two]
    have large : 2 ≤ logb 2 (2 * n) := by logs
    have digits : (Crypto.bitLen (n * 2 * (n * 2)) : ℝ) ≤ 3 * logb 2 (2 * n) := by logs [Crypto.bitLen]
    have rank : (n.log2 : ℝ) ≤ logb 2 (2 * n) := by logs
    have degree : (D : ℝ) ≤ 2 ^ D := by logs
    push_cast
    generalize logb 2 (2 * n) = L at *
    calc _ ≤ 4096 * L * (3 * L) ^ 6 * 2 ^ D := by gcongr
      _ = 4096 * 3 ^ 6 * 2 ^ D * L ^ 7 := by ring
      _ ≤ 2 ^ 22 * L ^ D * L ^ 7 := by gcongr; norm_num
      _ ≤ L ^ 22 * L ^ D * L ^ 7 := by gcongr
      _ = _ := by ring
  calc (babaiTime n : ℝ) ^ D
      = 2 ^ ((4096 * n.log2 * Crypto.bitLen (n * 2 * (n * 2)) ^ 6 * D : ℕ) : ℝ) * (2 ^ 4) ^ (34 * D) := by
        rw [babaiTime, rpow_natCast, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
    _ ≤ _ := by gcongr; exact one_le_two

/-- The form of the bound in Corollary 42.6 (a). -/
private theorem slow_le {β : ℝ} (hn : 1 ≤ n) (hβ : 2 ^ 4 ≤ β) {D C C' : ℕ} (hC : C + D + 34 * D + 29 ≤ C') :
    ((babaiTime n : ℝ) + 1) ^ D * β ^ C ≤ 2 ^ logb 2 (2 * n) ^ C' * β ^ C' := by
  have one : 1 ≤ logb 2 (2 * n) := by logs
  have pos : (1 : ℝ) ≤ babaiTime n := mod_cast Nat.two_pow_pos _
  calc _ ≤ (babaiTime n * β) ^ D * β ^ C := by gcongr; nlinarith
    _ ≤ 2 ^ logb 2 (2 * n) ^ (D + 29) * β ^ (34 * D) * β ^ D * β ^ C := by
        rw [mul_pow]
        gcongr
        exact babaiTime_pow_le hn hβ D
    _ ≤ _ := by
        rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
        gcongr ?_ ^ ?_ ^ ?_ * ?_ ^ ?_ <;> first | omega | linarith

end

/-! ## The size of an isometry -/

/-- By the inequality of Cauchy and Schwarz. -/
private theorem abs_entry_le {n : ℕ} {Q Q' : Matrix (Fin n) (Fin n) ℚ} {U : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef)
    (hU : IsIsometry Q' Q U) (i j) : |U i j| ≤ ⌈Q⁻¹ i i * Q' j j⌉ := by
  have column : quad Q ((ratM U).col j) = Q' j j := by
    rw [← hU.2, Matrix.mul_assoc]
    rfl
  exact_mod_cast (abs_intCast_le_mul hQ (z := U.col j) le_rfl column.le).trans (Int.le_ceil _)

/-- Isometries are short. -/
theorem small_isometry {Γ : Ctx} {n : Γ.ι → ℕ} {Q Q' : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} (hn : PolyU Γ n)
    (hQ : Poly Γ Q) (hQ' : Poly Γ Q') (posDef : ∀ i, (Q i).PosDef) :
    Small Γ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℤ) fun i U => IsIsometry (Q' i) (Q i) U :=
  have bound : Poly ((Γ.all fun i => Fin (n i)).all fun p => Fin (n p.1)) fun p =>
      ⌈(Q p.1.1)⁻¹ p.1.2.1 p.1.2.1 * Q' p.1.1 p.2.1 p.2.1⌉ := by poly
  have row := Small.lam (Γ := Γ.all fun i => Fin (n i)) (δ := fun _ _ => ℤ)
    (P := fun p k z => |z| ≤ ⌈(Q p.1)⁻¹ p.2.1 p.2.1 * Q' p.1 k k⌉) (.fin hn.weaken) (.int_abs_le bound)
  (Small.lam (P := fun i j v => ∀ k, |v k| ≤ ⌈(Q i)⁻¹ j j * Q' i k k⌉) (.fin hn) row).mono
    fun i _ => abs_entry_le (posDef i)

/-! ## The program -/

private derive_poly babaiTime [Crypto.bitLen] given unary m

open Program in
/-- ONE program executes the algorithm of Corollary 42.6 (a) and writes `g o` for its output `o`. Its first part `pre`
is `reduce`, after lines that form the query. -/
theorem _root_.QL.Sharp.Circuits.Good.solvesLip [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good) {ι : Type}
    {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} {q : ι → LipQuery}
    (hm : PolyU (.given x) fun i => (q i).m) (valid : ∀ i, (q i).Valid)
    {pre : ∀ i, Alg runSig (Option (Reduced (q i).m))}
    (timed : Timed (.given x) runAll pre (fun i => T 0 (q i).m (q i).m 1) fun i => T 0 1 (q i).m 1)
    (out_pre : ∀ i a, (pre i).Out runLaws.ans a → (𝒞.reduce (q i)).Out runLaws.ans a)
    (prob_pre : ∀ i bad, (pre i).prob runLaws bad = (𝒞.reduce (q i)).prob runLaws bad)
    {β : ℕ → Type} [∀ m, Enc (β m)] [∀ m, Enc.Injective (β m)]
    {g : ∀ {m}, Option (Matrix (Fin m) (Fin m) ℚ) → β m}
    (hg : ∀ {Γ : Ctx} {m : Γ.ι → ℕ} {o : ∀ i, Option (Matrix (Fin (m i)) (Fin (m i)) ℚ)}, PolyU Γ m → Poly Γ o →
      Poly Γ fun i => g (o i))
    (small : Small (.given x) _ fun i y => ∃ o, lipTask.Ok (q i) o ∧ g o = y) {u : ∀ i, Alg Five.circuitSig (β (q i).m)}
    (shown : ∀ i B l o, ((pre i).bind fun a => (conclude a).compute).Shown (display B) l (some o) →
      ((u i).subst 𝒞.run).Shown (display B) l (some (g o))) {ok good : ∀ i, β (q i).m → Prop}
    (sure : ∀ i o, lipTask.Ok (q i) o → ok i (g o) ∧ (lipTask.Good (q i) o → good i (g o))) :
    ∃ᵈ (P : Source₂) (C₀ : ℕ), ∃ books, ∀ C ≥ C₀, ∀ i, Five.Solves P.prog books (q i).m (x i) (u i)
      (fun b => T C (q i).m (q i).m b + 2 ^ logb 2 (2 * (q i).m) ^ C * b ^ C) (T C 1 (q i).m) (q i).ε (ok i)
      (good i) := by
  obtain ⟨o, given, gauge⟩ := opens_written x
  obtain ⟨steps, space, le⟩ := gauges_front hm hm (fun i => ⟨(valid i).pos, (valid i).pos⟩)
    (same := Eq on fun i => enc (q i).m) fun _ _ e => congrArg₂ _ (Enc.Injective.inj e) (Enc.Injective.inj e)
  have lip := h.solves_lip
  have found_ok i a out := lip.sure_found (valid i) a (out_pre i a out)
  replace hm := hm.le given
  obtain ⟨P, C₀, D, Λ, levels, H⟩ := o.slowly (fun _ _ => congrArg Prod.fst) (gauge steps) (gauge space)
    (fun _ => le _) (timed.le given) (Codes.babaiTime.poly hm)
    (f := fun _ a => g (found a)) (u := fun _ a => (conclude a).bind fun o => .pure (g o))
    ((lip.classical (hm.weaken.le Ctx.allow_le) (Poly.var.le Ctx.allow_le) (.allowed ..)).bind
      (.pure (hg (hm.weaken.le Ctx.allow_le).weaken .var)))
    (fun _ a _ => Sure.bind (yields_conclude a).sure fun _ e => .pure (e ▸ rfl))
    ((small.le given).mono fun _ _ ⟨a, out, e⟩ => ⟨_, found_ok _ a out, e⟩)
  obtain ⟨books, n, read, seen⟩ := exists_books_by_kind h.answersOn fun _ => levels
  refine ⟨P, C₀ + D + 34 * D + 29, books, fun C hC i => Five.Solves.mono (N := ((front (q i).m (q i).m +
    (babaiTime (q i).m + 1) ^ D) * · ^ C₀)) (s := (front 1 (q i).m * · ^ C₀)) ?_ (fun b hb => ?_) fun b hb => ?_⟩
  · rintro _ input ⟨rfl, given⟩
    obtain ⟨runs, achieves⟩ := H ⟨(i, input), rfl, given⟩
    obtain ⟨B, sees, seen⟩ := seen ⟨(i, input), rfl, given⟩ _
    have always : ((pre i).bind fun a => .pure (g (found a))).Sure runLaws.ans (ok i) :=
      Sure.bind (fun _ => id) fun a out => .pure (sure i _ (found_ok i a out)).1
    have likely : ((pre i).prob runLaws fun a => ¬good i (g (found a))) ≤ .ofReal (q i).ε :=
      (prob_mono fun a out => mt (sure i _ (found_ok i a out)).2).trans
        ((prob_pre ..).trans_le (lip.prob_found (valid i)))
    refine ⟨((runs B sees).mono fun l _ run => seen (fun _ _ => subset_rfl) ?_).runsCircuits,
      (achieves C₀ le_rfl).mono le_rfl le_rfl fun _ below =>
        succeeds_of_below below (mod_cast (valid i).eps.1.le) always likely⟩
    obtain ⟨_, a, _, reduced, rest, rfl⟩ := shown_bind.1 run
    obtain ⟨o, concluded, rfl⟩ := shown_map.1 rest
    exact shown i B _ o (reduced.bind concluded)
  · exact (add_mul ..).trans_le (add_le_add (T_mono (C := C₀) (by omega) le_rfl le_rfl le_rfl (by omega))
      (slow_le (valid i).pos (mod_cast le_trans (by norm_num) hb) hC))
  · exact T_mono (C := C₀) (by omega) le_rfl le_rfl le_rfl (by omega)

/-- Corollary 42.6 (a) on the trusted machine. -/
theorem exists_codeIsometry [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good) :
    ∃ᵈ (P : Source₂) (C₀ : ℕ), ∀ C ≥ C₀, CodeIsometry P.prog C := by
  let ι := {q : LipQuery // q.Valid}
  have input := Poly.given (x := fun q : ι => (q.1.q, q.1.G, q.1.G', q.1.ε))
  have first : Poly (.given _) fun q : ι => q.1.toGramQuery :=
    GramQuery.poly_of input.snd.fst.enum_of_matrix.un input.snd.fst input.snd.snd.snd
  have hq : Poly (.given _) fun q : ι => q.1 := LipQuery.poly_of first input.fst input.snd.snd.fst
  have small := (small_isometry (GramQuery.polyU_m first) (LipQuery.poly_G' hq) (GramQuery.poly_G first)
    (·.2.posDef')).bind (β := fun q : ι => Matrix (Fin q.1.m) (Fin q.1.m) ℚ) Poly.var.matrix_intCast.small
  obtain ⟨P, C₀, books, H⟩ := h.solvesLip (GramQuery.polyU_m first) (·.2) (h.solves_lip.quantum hq (·.2))
    (fun _ _ => id) (fun _ _ => rfl) (g := id) (fun _ ho => ho) (small.option.mono (by
      rintro q _ ⟨o, ok, rfl⟩ φ mem
      have integral := ratM_num fun _ => (ok φ mem).mulVec_mem
      exact ⟨_, isIsometry_iff.2 (integral.symm ▸ ok φ mem), integral.symm⟩))
    (u := fun q => Five.calls.lip q.1)
    (fun _ _ _ _ run => (Circuits.via_decompose.subst _).trans (𝒞.lip_eq _) ▸ run)
    fun _ _ ok => ⟨ok, id⟩
  exact ⟨P, C₀, fun C hC => ⟨books, fun x hm two code posDef eps => H C hC ⟨x, code.valid two hm posDef eps⟩⟩⟩

end QL.Iso
