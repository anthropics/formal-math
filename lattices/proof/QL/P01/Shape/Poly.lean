/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Shape
import QL.P01.Shape.Alpha
public import QL.Data.Number.Fin
import QL.Data.Sizes.Rules
import QL.P01.Shape.Basic

/-! # Shapes as data, and in polynomial time

A shape gives `δ` in unary; numbers of columns are in binary unless said otherwise. -/

public section

namespace QL

open Shape

section Data

variable {δ : ℕ}

instance : Enc.Injective (Shape δ) := ⟨fun _ _ h => DFunLike.coe_injective (Enc.Injective.inj (α := Fin δ → ℕ) h)⟩

theorem Shape.length_list_le (δ D : ℕ) : (Shape.list δ D).length ≤ (D + 1) ^ δ :=
  (List.length_filterMap_le _ _).trans
    (by simpa [Enumeration.card] using (Enumeration.card_eq (Fin δ → Fin (D + 1))).le)

end Data

variable {Γ : Ctx} {δ g m n D : Γ.ι → ℕ} {ν μ : ∀ i, Shape (δ i)}

@[poly_fwd] theorem PolyU.shape_rank (h : Poly Γ ν) : PolyU Γ δ :=
  (PolyEnum.enumCard (Poly.enum_of_fun (f := fun i => (ν i : Fin (δ i) → ℕ)) h)).congr fun _ => by simp

theorem Small.fin_nat (hδ : PBd Γ δ) (hD : Poly Γ D) : Small Γ (fun i => Fin (δ i) → ℕ) fun i f => ∀ a, f a ≤ D i :=
  finPi hδ (nat_le hD)

/-- Shapes whose numbers of columns are bounded are small. -/
theorem Small.shape (hδ : PBd Γ δ) (hD : Poly Γ D) : Small Γ (fun i => Shape (δ i)) fun i ν => ν.cols ≤ D i :=
  (fin_nat hδ hD).of_leafCount_le fun _ ν hν => ⟨ν, fun a => (ν.le_cols a).trans hν, le_rfl⟩

namespace Poly

@[poly] theorem shape_coe (h : Poly Γ ν) : Poly Γ fun i => (ν i : Fin (δ i) → ℕ) := h

@[poly] theorem shape_mk {f : ∀ i, Fin (δ i) → ℕ} {hf : ∀ i, Antitone (f i)} (h : Poly Γ f) :
    Poly Γ fun i => (⟨f i, hf i⟩ : Shape (δ i)) := h

@[poly] theorem shape_zero (hδ : PolyU Γ δ) : Poly Γ fun i => (0 : Shape (δ i)) :=
  pi_zero (α := fun _ => ℕ) (.fin hδ) (const 0)

@[poly] theorem shape_add (h : Poly Γ ν) (h' : Poly Γ μ) : Poly Γ fun i => ν i + μ i :=
  pi_add h.shape_coe h'.shape_coe (var.fst.nat_add var.snd)

@[poly] theorem shape_smul (hn : Poly Γ n) (h : Poly Γ ν) : Poly Γ fun i => n i • ν i :=
  pi_smul h.shape_coe (hn.weaken.nat_mul var)

@[poly] theorem shape_ω (hδ : PolyU Γ δ) (hg : Poly Γ g) : Poly Γ fun i => ω (δ i) (g i) := by
  exact shape_mk (by poly)

@[poly] theorem shape_row (h : Poly Γ ν) (hn : Poly Γ n) : Poly Γ fun i => (ν i).row (n i) := by
  exact dite (hn.nat_lt (PolyU.shape_rank h).toPoly) (app h.shape_coe.weakenSub (fin_mk hn.weakenSub)) (const 0)

@[poly] theorem shape_cols (h : Poly Γ ν) : Poly Γ fun i => (ν i).cols :=
  h.shape_row (const 0)

@[poly] theorem _root_.QL.Shape.mult.poly (h : Poly Γ ν) (hn : Poly Γ n) : Poly Γ fun i => (ν i).mult (n i) := by
  poly [mult]

@[poly] theorem shape_size (h : Poly Γ ν) : Poly Γ fun i => (ν i).size :=
  finset_sum_nat (finset_univ h.shape_coe.enum_of_fun) (app h.shape_coe.weaken var)

@[poly] theorem shape_colLen (h : Poly Γ ν) (hn : Poly Γ n) : PolyU Γ fun i => (ν i).colLen (n i) := by
  exact finset_card
    (finset_filter (finset_univ h.shape_coe.enum_of_fun) (hn.weaken.nat_lt (app h.shape_coe.weaken var)))

@[poly] theorem shape_reduced (h : Poly Γ ν) : Poly Γ fun i => (ν i).reduced :=
  fun_map (φ := fun i x => x - (ν i).mult (δ i)) h.shape_coe
    (var.nat_sub (mult.poly h (PolyU.shape_rank h).toPoly).weaken)

@[poly] theorem shape_isReduced (h : Poly Γ ν) : Poly Γ fun i => (ν i).IsReduced :=
  (mult.poly h (PolyU.shape_rank h).toPoly).nat_eq_zero

@[poly] theorem shape_sum {f : ∀ i, ℕ → Shape (δ i)} {s : Γ.ι → Finset ℕ} (hδ : PolyU Γ δ) (hs : Poly Γ s)
    (hf : Poly (Γ.ext (fun _ => ℕ) fun i k => k ∈ s i) fun p => f p.1 p.2.1) : Poly Γ fun i => ∑ k ∈ s i, f i k :=
  (finset_sum_pi (f := fun i k => (f i k : Fin (δ i) → ℕ)) (.fin hδ) hs hf var.nat_list_sum).of_enc fun _ => by
    rw [← coe_sum]; rfl

@[poly] theorem lamMinus (hg : Poly Γ g) (h : Poly Γ ν) (hc : PBd Γ fun i => (ν i).cols) :
    Poly Γ fun i => lamMinus (g i) (ν i) :=
  (shape_sum (.shape_rank h) (finset_range (.of_bd h.shape_cols hc))
    (shape_ω (PolyU.shape_rank h).weaken (hg.weaken.nat_sub (h.weaken.shape_colLen var).toPoly))).resize_small
    (.shape (PolyU.shape_rank h).bd h.shape_cols) fun _ => cols_lamMinus_le _

@[poly] theorem lamPlus (hg : Poly Γ g) (h : Poly Γ ν) (hc : PBd Γ fun i => (ν i).cols) :
    Poly Γ fun i => lamPlus (g i) (ν i) :=
  (shape_sum (.shape_rank h) (finset_range (.of_bd h.shape_cols hc))
    (shape_ω (PolyU.shape_rank h).weaken (hg.weaken.nat_add (h.weaken.shape_colLen var).toPoly))).resize_small
    (.shape (PolyU.shape_rank h).bd h.shape_cols) fun i => by
      rw [cols_sum]
      simpa using Finset.sum_le_card_nsmul (Finset.range (ν i).cols) _ 1 fun k _ =>
        cols_ω_le (δ := δ i) (g i + (ν i).colLen k)

@[poly] theorem nuOf (hg : Poly Γ g) (hm : Poly Γ m) (h : Poly Γ ν) (hc : PBd Γ fun i => (ν i).cols) :
    Poly Γ fun i => nuOf (g i) (m i) (ν i) := by
  have rank := PolyU.shape_rank h
  poly [QL.nuOf]

derive_poly tg tau delta0

@[poly] theorem mem_upTo (h : Poly Γ ν) (hD : Poly Γ D) : Poly Γ fun i => ν i ∈ upTo (δ i) (D i) :=
  (h.shape_cols.nat_le hD).congr_iff fun _ => Shape.mem_upTo.symm

@[poly] theorem mem_Aset (h : Poly Γ ν) (hg : Poly Γ g) (hm : Poly Γ m) :
    Poly Γ fun i => ν i ∈ Aset (δ i) (g i) (m i) := by
  have rank := (PolyU.shape_rank h).toPoly
  simp only [QL.mem_Aset]
  poly

@[poly] theorem mem_Pset (h : Poly Γ ν) (hg : Poly Γ g) (hn : Poly Γ n) :
    Poly Γ fun i => ν i ∈ Pset (δ i) (g i) (n i) := by
  have rank := PolyU.shape_rank h
  simp only [QL.mem_Pset]
  poly

@[poly] theorem antitone_nat {f : ∀ i, Fin (n i) → ℕ} (hf : Poly Γ f) : Poly Γ fun i => Antitone (f i) := by
  have index := hf.enum_of_fun
  change Poly Γ fun i => ∀ a b, a ≤ b → f i b ≤ f i a
  poly

@[poly] theorem shape_list (hδ : PolyU Γ δ) (hD : PolyU Γ D) (h : PBd Γ fun i => (D i + 2) ^ δ i) :
    Poly Γ fun i => Shape.list (δ i) (D i) := by
  have hJ : PolyEnum Γ fun i => Fin (δ i) → Fin (D i + 1) :=
    .pi (.fin hδ) (.fin (un_succ hD.weaken)) (h.of_le fun i => by simpa using Nat.pow_le_pow_left (by omega) _)
  have count : PBd Γ fun i => (D i + 1) ^ δ i := h.of_le fun i => Nat.pow_le_pow_left (by omega) _
  have points : PolyEnum Γ fun i => Fin (δ i) → Fin (D i + 1) :=
    hJ.resize_small (((Small.finPi hδ.bd (PolyEnum.fin hD.un_succ).small).list count)) fun i =>
      ⟨by simpa [Enumeration.card] using (Enumeration.card_eq (Fin (δ i) → Fin (D i + 1))).le, by simp⟩
  refine (list_filterMap points ?_).resize_small ((Small.shape hδ.bd hD.toPoly).list count)
    fun _ => ⟨Shape.length_list_le .., fun _ => Shape.mem_list.1⟩
  have hf := fun_map (φ := fun _ => Fin.val) (var (α := fun i => Fin (δ i) → Fin (D i + 1))
    (P := fun i x => x ∈ (Enumeration.list : List (Fin (δ i) → Fin (D i + 1))))) var.fin_val
  exact dite hf.antitone_nat (some (shape_mk hf.weakenSub)) none

end Poly

namespace PolyEnum

private theorem enum {s : ∀ i, Finset (Shape (δ i))} {hs : ∀ i, ∀ ν ∈ s i, ν.cols ≤ D i}
    (h : Poly Γ fun i => Shape.list (δ i) (D i))
    (h' : Poly (Γ.ext (fun i => Shape (δ i)) fun i ν => ν ∈ Shape.list (δ i) (D i)) fun p => p.2.1 ∈ s p.1) :
    Poly Γ fun i => (Shape.enum (s i) (D i) (hs i)).list :=
  (h.list_filter (q := fun i ν => decide (ν ∈ s i)) h'.decide).of_enc fun i => by
    change _ = enc (List.filterMap _ _)
    induction Shape.list (δ i) (D i) with
    | nil => rfl
    | cons ν l ih =>
      by_cases mem : ν ∈ s i <;> simp [mem, ih]
      rfl

@[poly] theorem upTo (hδ : PolyU Γ δ) (hD : PolyU Γ D) (h : PBd Γ fun i => (D i + 2) ^ δ i) :
    PolyEnum Γ fun i => upTo (δ i) (D i) :=
  enum (hs := fun _ _ => mem_upTo.1) (Poly.shape_list hδ hD h) (Poly.mem_upTo .var hD.toPoly.weaken)

@[poly] theorem Aset (hδ : PolyU Γ δ) (hg : Poly Γ g) (hm : PolyU Γ m) (h : PBd Γ fun i => (m i + 2) ^ δ i) :
    PolyEnum Γ fun i => Aset (δ i) (g i) (m i) :=
  enum (hs := fun _ _ h => (mem_Aset.1 h).1) (Poly.shape_list hδ hm h)
    (Poly.mem_Aset .var hg.weaken hm.toPoly.weaken)

@[poly] theorem Pset (hδ : PolyU Γ δ) (hg : Poly Γ g) (hn : PolyU Γ n) (h : PBd Γ fun i => (2 * n i + 2) ^ δ i) :
    PolyEnum Γ fun i => Pset (δ i) (g i) (n i) :=
  enum (hs := fun _ _ h => (mem_Aset.1 (mem_Pset.1 h).1).1)
    (Poly.shape_list hδ (Poly.un_mul (Poly.const (UnaryNumber.mk 2)) hn) h)
      (Poly.mem_Pset .var hg.weaken hn.toPoly.weaken)

end PolyEnum

end QL
