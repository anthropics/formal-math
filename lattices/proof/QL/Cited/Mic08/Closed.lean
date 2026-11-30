/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.Mic08.Minima
public import QL.Algo.Problems.Untold
import QL.Algo.Lattice.Basis.Solve

/-! # [Mic08] on the trusted machine

Euclidean norm, rank `n` in dimension `d`. The programs are deterministic and work with any oracle that answers
instances by solutions. -/

public section

namespace QL.Common.Mic08

open GMSS99

/-! ## The texts as reductions -/

private theorem fits_SVP' {d n g : ℕ} {γ : ℝ} (hγ : γ ≤ 2 ^ g) : (SVP' n γ d).Fits (solBd g) := fun x _ _ hv =>
  le_solBd (Nat.le_add_right ..) (mem_latP_iff_qlat.2 hv.1.mem) <| (hv.2 _ (uses_col ..)).trans <|
    (mul_le_mul hγ (norm_col_le_leafCount _ x.2) (norm_nonneg _) (by positivity)).trans_eq (pow_add ..).symm

private theorem red_smp : SoundRed 0 SMPIn @SVP' (fun B => smp B) fun _ _ _ => SameLat where
  sound _ hγ hB := ⟨sure_smp hγ hB, asks_smp hB⟩
  posed := And.left
  fits := fits_SVP'
  dim hB inst := (shape_of_isBasis hB inst).1
  time short solved hg hB _ one le inst :=
    brisk_smp (short.mono fun _ _ _ => trivial) (shape_of_isBasis hB inst).2 hg one le hB inst solved

private theorem red_sap : SoundRed 0 SAPIn @SVP' (fun x => sap x) fun _ _ _ x => SameLat x.1 where
  sound _ _ hx := ⟨sure_sap hx, asks_sap hx.1⟩
  posed := And.left
  fits := fits_SVP'
  dim hx _ := hx.fst.enum_of_matrix.un
  time short _ _ hx _ _ _ inst :=
    brisk_sap (short.mono fun _ _ _ => trivial) (shape_of_isBasis hx.fst fun i => (inst i).1).2 hx
      fun i => (inst i).1

private theorem red_svp' : SoundRed 0 @SVP' CVPIn @svp' fun _ _ _ x => Inside x.1 where
  sound _ hγ hx := ⟨sure_svp' hγ hx, asks_svp' hx⟩
  posed := And.left
  fits := fits_CVP
  dim hx _ := hx.fst.enum_of_matrix.un
  time short _ _ hx _ _ _ inst :=
    brisk_svp' (short.mono fun _ _ _ => trivial) (shape_of_isBasis hx.fst inst).2 hx inst

private theorem red_sapCvp : SoundRed 0 SAPIn CVPIn (fun x => sapCvp x) fun _ _ _ x => Inside x.1 where
  sound _ hγ hx := ⟨sure_sapCvp hγ hx, asks_sapCvp hx.1⟩
  posed := And.left
  fits := fits_CVP
  dim hx _ := hx.fst.enum_of_matrix.un
  time short _ _ hx _ _ _ inst :=
    sapCvp.brisk (short.mono fun _ _ _ => trivial) (shape_of_isBasis hx.fst fun i => (inst i).1).2 hx
      fun i => (inst i).1

private theorem red_smpCvp :
    SoundRed 0 (fun n γ d =>
      ⟨HasIndependentColumns, fun B v => (SMPIn n γ d).IsSolution B v ∧ (SIVP n γ d).IsSolution B v⟩)
    CVPIn (fun B => smpCvp B) fun _ _ _ => Inside where
  sound _ hγ hB := ⟨(sure_smpCvp hγ hB).mono fun _ ⟨v, hv, minima⟩ =>
    ⟨v, hv, minima, (sub_SIVP_SMP (zero_le_one.trans hγ) _ hB).2 v minima⟩, asks_smpCvp hB⟩
  posed := And.left
  fits := fits_CVP
  dim hB inst := (shape_of_isBasis hB inst).1
  time short solved hg hB _ one le inst :=
    brisk_smpCvp (short.mono fun _ _ _ => trivial) (shape_of_isBasis hB inst).2 hg one le hB inst solved

/-! ## The programs -/

/-- A reduction between lattice problems has a program. -/
theorem exists_via {I I' : ℕ → ℕ → Type} {O : ℕ → ℕ → Type} {e : ℕ → ℕ} {r : ℕ} [∀ d n, Enc (I d n)]
    [∀ d n, Enc (I' d n)] [∀ d n, Enc (O d n)] [∀ d n, Enc.Injective (I' d n)] [∀ d n, Enc.Injective (O d n)]
    {A : ∀ n (_ : ℝ) d, Search (I d n) fun _ => O d n} {B : ∀ n (_ : ℝ) d, Search (I' d n) fun _ => RatVector (e d)}
    {t : ∀ {d n} (_ : I d n), Alg (askSig (I' d n) fun _ => RatVector (e d)) (Option (O d n))} {ok}
    (h : SoundRed r A B @t ok) (total : ∀ {d n γ}, 1 ≤ γ → (B n γ d).Total) :
    ∃ᵈ (s : Tape.Source × ℕ) (k : ℕ), ∀ (d n g : ℕ) (γ : ℝ), r ≤ n → 1 ≤ γ → γ ≤ 2 ^ g → ∀ x, (A n γ d).IsInstance x →
      Via (asker s) k g x (B n γ d) (t x) (ok n γ d x) ((A n γ d).IsSolution x) := by
  obtain ⟨s, runs⟩ := h.exists_asker
  obtain ⟨k, short⟩ := h.exists_short
  refine ⟨s, k, fun d n g γ rank one le x hx => ?_⟩
  obtain ⟨text, output⟩ := runs d n g γ rank one le x hx
  exact ⟨total one, (h.sound rank one hx).asks, short d n g γ rank one le x hx, text, (total one).spec, output⟩

/-- [Mic08, Theorem 2] -/
theorem exists_smp : ∃ᵈ (s : Tape.Source × ℕ) (k : ℕ), Theorem2 (asker s) k := by
  obtain ⟨s, k, via⟩ := exists_via red_smp total_SVP'
  exact ⟨s, k, inferInstance, fun d n g γ => via d n g γ n.zero_le⟩

/-- [Mic08, Theorem 3] -/
theorem exists_svp' : ∃ᵈ (s : Tape.Source × ℕ) (k : ℕ), Theorem3 (asker s) k := by
  obtain ⟨s, k, via⟩ := exists_via red_svp' total_CVP
  exact ⟨s, k, fun d n g γ => via d n g γ n.zero_le⟩

/-- [Mic08, Corollary 4]: the output solves SMP and SIVP. -/
theorem exists_smpCvp : ∃ᵈ (s : Tape.Source × ℕ) (k : ℕ), Corollary4 (asker s) k := by
  obtain ⟨s, k, via⟩ := exists_via red_smpCvp total_CVP
  exact ⟨s, k, inferInstance, fun d n g γ => via d n g γ n.zero_le⟩

/-- [Mic08, Corollary 5], from SAP to SVP', and with Theorem 3 from SAP to CVP. -/
theorem exists_sap : ∃ᵈ (s : Tape.Source × ℕ) (s' : Tape.Source × ℕ) (k : ℕ) (k' : ℕ),
    Corollary5 (asker s) (asker s') k k' := by
  obtain ⟨s, k, alone⟩ := exists_via red_sap total_SVP'
  obtain ⟨s', k', composed⟩ := exists_via red_sapCvp total_CVP
  exact ⟨s, s', k, k', inferInstance, fun d n g γ one le x hx =>
    ⟨alone d n g γ n.zero_le one le x hx, composed d n g γ n.zero_le one le x hx⟩⟩

end QL.Common.Mic08
