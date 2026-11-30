/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.Reg09.Main
public import QL.Cited.Reg09.Classical.Indep
import QL.Cited.Reg09.Eff.LWE
import QL.Algo.Lattice.Basis.Poly
import QL.Algo.Lattice.Basis.Babai
import QL.Cited.Reg09.Classical.Conv
import QL.Run.Party.Texts.Lines
import QL.Algo.Lattice.Basis.ListsPoly
public import QL.Close.Party.Next
import QL.Lattice.Euclid.Sub.Primitive
public import QL.Crypto.Game

/-! # Reg09: the classical algorithms are efficient -/

public section

namespace QL

open Common Cryptography Process Reg09

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
  {ex : Γ.ι → Bool} {n m q p P κ k : Γ.ι → ℕ} {B : ∀ i, RatMatrix (n i) (n i)} {a w : Γ.ι → ℚ}

namespace Reg09

theorem poly_zero_samples (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q) (hP : Poly Γ P) :
    Poly Γ fun i => (0 : Samples (ZMod (q i)) (ZMod (P i)) (m i) (n i)) :=
  (Poly.pi_zero (.fin hm) (.pi_zero (.fin hn) hq.zmod_zero)).mk (.pi_zero (.fin hm) hP.zmod_zero)

theorem polyDec_samples (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q) (hp : PolyU Γ p) :
    PolyDec Γ fun i => Samples (ZMod (q i)) (ZMod (2 ^ p i)) (m i) (n i) :=
  (PolyDec.matrix (.fin hm) (.fin hn) (.zmod hq)).prod (.pi (.fin hm) (.zmod ((Poly.const 2).nat_pow hp)))

@[poly] theorem poly_point {c : ∀ i, Coef (n i)} (hB : Poly Γ B) (hc : Poly Γ c) :
    Poly Γ fun i => point (B i) (c i) := by
  have := hc.enum_of_fun; poly [point]

@[poly] theorem poly_dualB (hB : Poly Γ B) : Poly Γ fun i => dualB (B i) := by
  have := hB.enum_of_matrix
  poly [dualB]

theorem poly_nearest {x : ∀ i, RatVector (n i)} (hB : Poly Γ B) (hx : Poly Γ x) (h : ∀ i, HasIndependentColumns (B i)) :
    Poly Γ fun i => nearest (B i) (x i) :=
  poly_latCoef hB.matrix_inv (poly_babai hB.enum_of_matrix (poly_lllOf hB.enum_of_matrix hB h)
    (fun i => (h i).isBasis_lllOf) hx)

@[poly] theorem eff_onGrid (hn : PolyU Γ n) (hk : Poly Γ k) (hw : Poly Γ w) :
    Eff Γ (fun _ => false) fun i => onGrid (n i) (k i) (w i) := by
  have coord : Eff Γ (fun _ => false) fun i => floorLaw (k i * √(w i)) 0 :=
    (Eff.floorLaw_sqrt (p := fun _ => 0) (γ := fun i => k i ^ 2 * w i) (c := fun _ => 0) (.un_const 0) (by poly)
      (by poly)).congr fun i => by simp [Real.sqrt_mul]
  poly [onGrid]

variable (Γ B) in
/-- The reduced basis `C`, the grid and the inverses of both bases have been computed. -/
structure Booted (C : ∀ i, RatMatrix (n i) (n i)) : Prop where
  reduced : Poly Γ C
  grid : Poly Γ fun i => (C i).den
  inverse : Poly Γ fun i => (B i)⁻¹
  reducedInverse : Poly Γ fun i => (C i)⁻¹

local_rules [le] Booted

theorem Booted.effT_draw {ans : ∀ i, AllowedAnswers (S i)} {C : ∀ i, RatMatrix (n i) (n i)} (h : Booted Γ B C)
    (hw : Poly Γ w) :
    EffT Γ (fun _ => false) ans fun i => bootDraw (B i) (C i) (C i).den (w i) := by
  have hn := h.reduced.enum_of_matrix
  refine .bind_do (.sample (eff_onGrid hn.un h.grid hw)) (.step (poly_latCoef h.inverse.weaken ?_))
  have rest {P} : Poly (Γ.ext (fun i => RatVector (n i)) P) fun p => modCell (C p.1) p.2.1 :=
    poly_modCell h.reduced.weaken h.reducedInverse.weaken .var
  poly

/-- Reg09 Lemma 3.2, the running time: one reduction and two inversions serve all samples. -/
theorem effT_boot {ans : ∀ i, AllowedAnswers (S i)} {α : Γ.ι → Type} [∀ i, Enc (α i)]
    {t : ∀ i, (ℚ → Text (S i) (Coef (n i))) → Text (S i) (α i)} (hB : Poly Γ B) (h : ∀ i, HasIndependentColumns (B i))
    (ht : ∀ {P : ∀ i, RatMatrix (n i) (n i) → Prop} {P' Q},
      Booted (((Γ.ext _ P).ext (fun _ => ℕ) P').ext
        (fun p => RatMatrix (n p.1.1) (n p.1.1) × RatMatrix (n p.1.1) (n p.1.1)) Q)
        (fun p => B p.1.1.1) (fun p => p.1.1.2.1) →
      EffT (((Γ.ext _ P).ext _ P').ext _ Q) (fun _ => false) (fun p => ans p.1.1.1)
        fun p => t p.1.1.1 (bootDraw (B p.1.1.1) p.1.1.2.1 (Matrix.den p.1.1.2.1))) :
    EffT Γ (fun _ => false) ans fun i => bootText (B i) (t i) :=
  have hn := hB.enum_of_matrix
  .bind (effT_basisText hB h) <| .step_share Poly.var.matrix_den fun grid =>
    .share ((Poly.matrix_inv hB).weaken.mk (.matrix_inv .var)).weaken
      fun inverses => ht ⟨Poly.var.weaken.weaken, grid.weaken, inverses.fst, inverses.snd⟩

/-- The state after `j` rounds: `x_(j+1) = (x - D b)/q^j` with `|b| ≤ q^j`, and `j` residues. -/
private theorem out_residueRounds {n q j : ℕ} [NeZero q] {D : RatMatrix n n} {x : RatVector n} {s}
    (h : (residueRounds D q x j).CanReturn ⊤ s) :
    (∃ b : Coef n, (∀ i, |b i| ≤ q ^ j) ∧ s.1 = (q ^ j : ℚ)⁻¹ • (x - point D b)) ∧ s.2.length ≤ j ∧
      ∀ a ∈ s.2, ∀ i, |a i| < q := by
  unfold residueRounds at h
  induction j generalizing s with
  | zero => exact h ▸ ⟨⟨0, by simp, by simp [point, ← Pi.zero_def]⟩, le_rfl, nofun⟩
  | succ j ih =>
    obtain ⟨s, hs, h⟩ := out_bind.1 h
    obtain ⟨a, -, rfl⟩ := out_bind.1 h
    obtain ⟨⟨b, bounded, target⟩, length_le, residues⟩ := ih hs
    have residue_lt i : |((a i).val : ℤ)| < q := by
      rw [Nat.abs_cast]
      exact mod_cast (a i).val_lt
    refine ⟨⟨fun i => b i + q ^ j * (a i).val, fun i => ?_, ?_⟩, Nat.succ_le_succ length_le,
      List.forall_mem_cons.2 ⟨residue_lt, residues⟩⟩
    · calc |b i + q ^ j * (a i).val| ≤ |b i| + q ^ j * |((a i).val : ℤ)| := by
            simpa only [abs_mul, abs_pow, Nat.abs_cast q] using abs_add_le (b i) (q ^ j * (a i).val)
        _ ≤ q ^ j + q ^ j * (q - 1) := by
            gcongr
            exacts [bounded i, Int.le_sub_one_of_lt (residue_lt i)]
        _ = q ^ (j + 1) := by ring
    · have : (q : ℚ) ≠ 0 := NeZero.ne _
      ext i
      simp only [target, point, Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      push_cast
      simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ ((q : ℚ) ^ j), ← Finset.mul_sum]
      field

private theorem effT_lift {ans : ∀ i, AllowedAnswers (S i)} {l : ∀ i, List (Coef (n i))} {c : ∀ i, Coef (n i)}
    (hq : Poly Γ q) (hl : Poly Γ l) (hc : Poly Γ c) (h : ∀ i, ∀ a ∈ l i, ∀ j, |a j| < q i) :
    EffT Γ ex ans fun i => (l i).foldlM (fun a a' => step [2009, 3, 5, 2] ((q i : ℤ) • a + a')) (c i) := by
  have hn := hc.enum_of_fun
  have bounded := (Small.int_abs_le (a := fun i => (∑ j, |c i j| + 1) * (q i + 1) ^ (l i).length) (by poly)).pi hn
  refine .foldlM' (fun i u a => ∀ j, |a j| + 1 ≤ (∑ j, |c i j| + 1) * q i ^ u.length) hl hc (fun i j => ?_)
    (fun i u y v a split ha _ o j => eq_of_out_step o ▸ ?_) (bounded.mono fun i a ⟨u, v, hu, ha⟩ j => ?_) (by poly)
  · simpa using Finset.single_le_sum (f := fun j => |c i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  · have residue_lt : |y j| < q i := h i y (by simp [split]) j
    calc |((q i : ℤ) • a + y) j| + 1 ≤ q i * |a j| + |y j| + 1 := by
          simpa [abs_mul] using abs_add_le (q i * a j) (y j)
      _ ≤ (|a j| + 1) * q i := by linarith
      _ ≤ (∑ j, |c i j| + 1) * q i ^ u.length * q i := by
          gcongr
          exact ha j
      _ = _ := by rw [List.length_append, List.length_singleton, pow_succ, mul_assoc]
  · calc |a j| ≤ |a j| + 1 := le_add_of_nonneg_right zero_le_one
      _ ≤ (∑ j, |c i j| + 1) * q i ^ u.length := ha j
      _ ≤ (∑ j, |c i j| + 1) * (q i + 1 : ℤ) ^ u.length := by gcongr; simp
      _ ≤ _ := by gcongr; exacts [by simp, by simp [hu]]

private theorem small_residueRounds [∀ i, NeZero (q i)] {x : ∀ i, RatVector (n i)} (hn' : PolyU Γ n) (hB : Poly Γ B)
    (hq : Poly Γ q) (hx : Poly Γ x) : Small Γ (fun i => RatVector (n i) × List (Coef (n i))) fun i s =>
      ∃ j ≤ n i, (residueRounds (B i) (q i) (x i) j).CanReturn ⊤ s := by
  have hn := PolyEnum.fin hn'
  have offsets := (Small.un hn'.bd).prod ((Small.int_abs_le (a := fun i => q i ^ n i) (by poly)).pi hn)
  have targets := offsets.image (f := fun i p => (q i ^ p.1.n : ℚ)⁻¹ • (x i - point (B i) p.2)) (by poly)
  have residues := ((Small.int_abs_le (a := fun i => q i) (by poly)).pi hn).list hn'.bd
  refine (targets.prod residues).mono fun i s ⟨j, hj, hs⟩ => ?_
  obtain ⟨⟨b, bounded, target⟩, length_le, residue_lt⟩ := out_residueRounds hs
  have bounded' k : |b k| ≤ q i ^ n i := (bounded k).trans (pow_le_pow_right₀ (mod_cast NeZero.pos (q i)) hj)
  exact ⟨⟨(⟨j⟩, b), ⟨hj, bounded'⟩, target⟩, length_le.trans hj, fun a ha k => (residue_lt a ha k).le⟩

/-- Reg09 Lemma 3.5, the running time. -/
theorem effT_fromMod [∀ i, NeZero (q i)] {x : ∀ i, RatVector (n i)} (hn' : PolyU Γ n) (hB : Poly Γ B)
    (inverse : Poly Γ fun i => (B i)⁻¹) (hq : Poly Γ q) (hx : Poly Γ x) (h : ∀ i, HasIndependentColumns (B i)) :
    EffT Γ (S := fun i => functionInterface (RatVector (n i)) (Secret (n i) (q i))) ex (fun _ => ⊤)
      fun i => fromModText (B i) (q i) (x i) := by
  have hn := PolyEnum.fin hn'
  refine .bind_do (.iter hn' (by poly) (.bind (.put Poly.var.snd.fst ?_) (by poly)) ?_)
    (.bind_do (effT_babaiText_of hB.weaken (fun _ => h _) inverse.weaken (by poly))
      (effT_lift hq.weaken⁺ (by poly) .var
        fun p => (out_residueRounds (party_iter .. ▸ out_party.2 p.1.2.2 :)).2.2))
  · exact ((Small.zmod hq).pi hn).weaken.mono fun _ _ _ _ => trivial
  · exact (small_residueRounds hn' hB hq hx).mono fun i s ⟨j, hj, hs⟩ => ⟨j, hj, (party_iter .. ▸ out_party.2 hs :)⟩

@[poly] theorem eff_toSample {x : ∀ i, RatVector (n i)} {c : ∀ i, Coef (n i)} (hB : Poly Γ B) (hq : Poly Γ q)
    (hP : PolyU Γ P) (hw : Poly Γ w) (hx : Poly Γ x) (hc : Poly Γ c) :
    Eff Γ (fun _ => false) fun i => toSample (B i) (q i) (P i) (w i) (x i) (c i) := by
  have := hc.enum_of_fun; poly [toSample]

/-- Reg09 Lemma 3.4 (with Lemma 3.11), the running time. -/
theorem effT_decoder [Γ.Metered] [∀ i, NeZero (q i)] {x : ∀ i, RatVector (n i)} {ξ : ∀ i, List (Coef (n i))}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q) (hp : PolyU Γ p) (hk : PolyU Γ k) (hκ : PolyU Γ κ) (ha : Poly Γ a)
    (hB : Poly Γ B) (hξ : Poly Γ ξ) (hx : Poly Γ x) (h : ∀ i, HasIndependentColumns (B i)) :
    EffT Γ (S := fun i => lweSig (n i) (m i) (q i) (p i)) (fun _ => false) (fun _ => ⊤)
      fun i => decoderText (m i) (q i) (p i) (k i) (κ i) (a i) (B i) (ξ i) (x i) := by
  have h0 : Poly Γ fun i => (0 : Coef (n i)) := by poly
  have hP : PolyU Γ fun i => digits (m i) (p i) (a i) := by
    have := hm.toPoly
    unfold digits
    poly
  have secret := small_option (small_secret hn hq)
  have given : Small Γ (fun i => Coef (n i)) fun i v => v = 0 ∨ ∃ _ : Unit, v ∈ ξ i :=
    (h0.small.or (.mem hξ)).mono fun _ _ => Or.imp_right fun h => Exists.elim h fun _ => id
  have inverse : Poly Γ fun i => (dualB (B i))⁻¹ := hB.transpose_sq.congr fun i => (inv_dualB (h i)).symm
  have dual := poly_dualB hB
  keep dual
  refine .fed (by poly) h0 secret.weaken (.answered (fun _ _ => True)
    (effT_fromMod hn dual inverse hq hx fun i => isBasis_dualB (h i)) (fun _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (.bind (.transformed secret.weaken⁺ given.weaken ?_ ?_) (by poly)))
  · exact eff_toSample hB.weaken⁺ hq.weaken⁺ hP.weaken⁺ (by poly) (Poly.weaken .var) .var
  · exact (effT_anyRate hn hq hm hp hP hk hκ ha).weaken.anti fun _ y _ _ => by rcases y with (_ | _) | _ <;> trivial

@[poly] theorem polyU_supply (hn : PolyU Γ n) (hm : PolyU Γ m) (hk : PolyU Γ k) (hκ : PolyU Γ κ) :
    PolyU Γ fun i => supply (n i) (m i) (k i) (κ i) := by
  unfold supply rateCalls grid
  poly

@[poly] theorem poly_width (hn : PolyU Γ n) (hq : Poly Γ q) (ha : Poly Γ a) (hw : Poly Γ w) (hk : PolyU Γ k) :
    Poly Γ fun i => width (n i) (q i) (a i) (w i) (k i) := by
  have := hn.toPoly; poly [width]

/-- Reg09 Theorem 3.1, the classical part of the running time. -/
theorem effT_dgs (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q) (hk : PolyU Γ k) (hκ : PolyU Γ κ) (ha : Poly Γ a)
    (hB : Poly Γ B) (hw : Poly Γ w) (h : ∀ i, HasIndependentColumns (B i)) :
    EffT Γ (S := fun i => stepSig (n i) (List (Coef (n i)))) (fun _ => false) (fun _ => Query.Output)
      fun i => dgsText (m i) (q i) (k i) (κ i) (a i) (B i) (w i) := by
  have hN := polyU_supply hn hm hk hκ
  have h3 : PolyU Γ fun i => 3 * n i := by poly
  have first : Poly Γ fun i => width (n i) (q i) (a i) (w i) (3 * n i) := by poly
  keep first
  refine .bind_do (effT_boot hB h fun ready => .times hN.weaken⁺ (ready.effT_draw first.weaken⁺))
    (.bind_do (.iter h3.weaken .var (.bind (.step (by poly)) (.times hN.weaken⁺ ?_)) ?_) (by poly))
  · refine (fun hx => .put hx (small_output (poly_head hx))) (poly_query (by poly) .var (by poly) (by poly))
  have outputs := ((Small.un h3.bd).bind (β := fun i => Coef (n i)) (small_output (Γ := Γ.ext (fun _ => UnaryNumber) _)
    (Ξ := fun _ => Unit) (x := fun p => ⟨B p.1, width (n p.1) (q p.1) (a p.1) (w p.1) p.2.1.n, κ p.1, ()⟩)
    (poly_query hB.weaken (by poly) hκ.weaken .unit))).list hN.bd
  refine (Poly.var.small.or outputs.weaken).mono ?_
  rintro ⟨i, ξ, _⟩ l ⟨_ | j, hj, hl⟩
  · exact .inl hl
  obtain ⟨y, -, hl⟩ := out_bind.1 hl
  obtain ⟨r, hr, hl⟩ := out_bind.1 hl
  obtain rfl := eq_of_out_step hr
  exact .inr ⟨(out_times hl).1.le, fun c hc =>
    ⟨⟨3 * n i - 1 - j⟩, by dsimp only; omega, out_put.1 ((out_times hl).2 c hc)⟩⟩

/-- The basis, the widths and the precision of the quantum steps. -/
theorem small_heads (hn : PolyU Γ n) (hq : Poly Γ q) (hκ : PolyU Γ κ) (ha : Poly Γ a) (hB : Poly Γ B) (hw : Poly Γ w) :
    Small Γ (fun i => Query (n i) Unit) fun i y =>
      ∃ j < 3 * n i, y = ⟨B i, width (n i) (q i) (a i) (w i) j, κ i, ()⟩ :=
  ((Small.un (by poly : PolyU Γ fun i => 3 * n i).bd).image
    (f := fun i u => ⟨B i, width (n i) (q i) (a i) (w i) u.n, κ i, ()⟩)
    (by poly [poly_query])).mono fun _ _ ⟨j, lt, e⟩ => ⟨⟨j⟩, lt.le, e⟩

/-- The answers of the quantum step are short. -/
theorem small_step {Ξ : Γ.ι → Type} [∀ i, Enc (Ξ i)] {ok} :
    Small (Γ.query (fun i => stepSig (n i) (Ξ i)) ok) (fun p => Coef (n p.1)) fun p => Query.Output p.2.1 :=
  small_output (Γ := Γ.ext (fun i => Query (n i) (Ξ i)) ok) (poly_head .var)

/-! ## Lemma 3.17 -/

private theorem shortestSet_eq {n : ℕ} (S : List (RatVector n)) (l : List (List (RatVector n))) : shortestSet S l =
    ((l.map fun U => (U, P02.maxNormSq U)).foldl (fun T U => if U.1.length = n ∧ U.2 < T.2 then U else T)
      (S, P02.maxNormSq S)).1 := by
  unfold shortestSet
  induction l generalizing S with
  | nil => rfl
  | cons U l ih =>
    simp only [List.map_cons, List.foldl_cons]
    split_ifs <;> exact ih _

/-- The length of each set is computed once. -/
theorem poly_shortestSet {S : ∀ i, List (RatVector (n i))} {l : ∀ i, List (List (RatVector (n i)))} (hn : PolyU Γ n)
    (hS : Poly Γ S) (longest : Poly Γ fun i => P02.maxNormSq (S i)) (hl : Poly Γ l) :
    Poly Γ fun i => shortestSet (S i) (l i) := by
  simp only [shortestSet_eq]
  have lengths : Poly Γ fun i => (l i).map fun U => (U, P02.maxNormSq U) := by poly
  exact Poly.fst (.foldl_grow lengths (hS.mk longest) (by poly) fun _ x y => by split_ifs <;> omega)

/-- All answers are read with one inverse of the basis. -/
theorem poly_coefOf {x : ∀ i, RatVector (n i)} (hB : Poly Γ B) (inverse : Poly Γ fun i => (B i)⁻¹) (hx : Poly Γ x) :
    Poly Γ fun i => coefOf (B i) (x i) := by
  have := hx.enum_of_fun
  have coef := poly_latCoef inverse hx
  poly [coefOf]

/-- The widths that Lemma 3.17 asks for. -/
theorem small_givp (hB : Poly Γ B) (h : ∀ i, HasIndependentColumns (B i)) :
    Small Γ (fun _ => ℚ) fun i w => ∃ j ≤ 2 * n i, w = P02.maxNormSq (reduced (B i)) / 4 ^ j := by
  have hn := hB.enum_of_matrix
  have length : Poly Γ fun i => P02.maxNormSq (reduced (B i)) := by poly [reduced]
  exact ((Small.un ((PBd.const 2).mul hn.un.bd)).image (f := fun i u => P02.maxNormSq (reduced (B i)) / 4 ^ u.n)
    (by poly)).mono fun _ _ ⟨j, le, e⟩ => ⟨⟨j⟩, le, e⟩

/-- Reg09 Lemma 3.17, the running time. -/
theorem effT_givp {G : ∀ i, ℚ → Coef (n i) → Prop} (hB : Poly Γ B) (h : ∀ i, HasIndependentColumns (B i))
    (hG : Small (Γ.ext (fun _ => ℚ) fun i w => ∃ j ≤ 2 * n i, w = P02.maxNormSq (reduced (B i)) / 4 ^ j)
      (fun p => Coef (n p.1)) fun p => G p.1 p.2.1) :
    EffT Γ (S := fun i => dgsSig (n i)) ex G fun i => givpText (B i) := by
  have hn := hB.enum_of_matrix
  let Θ := (Γ.ext (fun i => List (RatVector (n i))) fun i S => S = reduced (B i)).ext (fun _ => ℚ) fun p x =>
    x = P02.maxNormSq p.2.1
  let Δ := Θ.ext (fun _ => ℕ) fun p x => x ∈ List.range (2 * n p.1.1 + 1)
  have hw : Poly Δ fun p => p.1.2.1 / 4 ^ p.2.1 := by
    unfold Δ Θ at *
    poly
  have basis : EffT Γ (S := fun i => dgsSig (n i)) ex G fun i =>
      ((basisText (B i)).unfold ⊤).inside.bind fun C => step [2009, 3, 17, 1] (P02.cols C) :=
    .bind (effT_basisText hB h) (by poly)
  have reduces i S (o : (((basisText (B i)).unfold ⊤).inside.bind fun C => step [2009, 3, 17, 1] (P02.cols C)).CanReturn
      (AllowedAnswers.add (S := dgsSig (n i)) (G i) ⊤) S) : S = reduced (B i) := by
    obtain ⟨C, hC, o⟩ := out_bind.1 o
    rw [eq_of_out_step o, (meets_basisText (h i)).out_unfold hC, reduced]
  have samples : Small (Δ.ext (fun _ => ℚ) fun p w => w = p.1.2.1 / 4 ^ p.2.1) (fun p => Coef (n p.1.1.1.1))
      fun p => G p.1.1.1.1 p.2.1 := hG.le (Ctx.Le.refl.ext.ext.ext.ext.cut .var
    fun ⟨⟨⟨⟨_, _, set⟩, _, longest⟩, j, round⟩, _, width⟩ =>
      ⟨j, Nat.le_of_lt_succ (List.mem_range.1 round), set ▸ longest ▸ width⟩)
  have round : EffT Δ (S := fun p => dgsSig (n p.1.1.1)) (fun p => ex p.1.1.1) (fun p => G p.1.1.1) fun p =>
      (step [2009, 3, 17, 2] (p.1.2.1 / 4 ^ p.2.1)).bind fun w => (times (n p.1.1.1 ^ 2) (put w)).bind fun Si =>
        step [2009, 3, 17, 3] (pickBasis (Si.map (point (B p.1.1.1)))) := by
    unfold Δ Θ at *
    exact .bind' (.step hw) (fun _ _ => eq_of_out_step)
      (.bind (.times (by poly) (.put (by exact Poly.var) samples)) (by poly))
  have longest : Poly Θ fun p => P02.maxNormSq p.1.2.1 := Poly.var.congr fun p => p.2.2
  have shortest {P} :
      Poly (Θ.ext (fun p => List (List (RatVector (n p.1.1)))) P) fun p => shortestSet p.1.1.2.1 p.2.1 :=
    poly_shortestSet hn.un.weaken⁺ Poly.var.weaken.weaken longest.weaken .var
  exact EffI.congr (.bind' basis reduces (.bind' (.step (by poly)) (fun _ _ => eq_of_out_step)
    (.bind_do (.mapM (by poly) round) (.bind_do (.step shortest) (by poly))))) fun _ => bind_assoc' ..

end Reg09

end QL
