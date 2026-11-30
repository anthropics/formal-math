/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Stab.Conversion.Blocks
import QL.Data.Matrix.Basic
public import QL.P01.Stab.Conversion.Find
import QL.P01.Stab.Conversion.EchelonOp

/-! # Algorithm 32.14 on the bit strings, with lists of fixed lengths (proof of Proposition 32.15) -/

public section

namespace QL

open Crypto Sieve F2 Stab

namespace Stab

variable {Γ Z : Type} [Group Γ] [Fintype Z] [DecidableEq Z] {n m c M : ℕ}

variable (e : Γ ≃ V n)

theorem FindsGenerators.mono {e : Γ ≃ V n} {K H len len' err err'} (h : FindsGenerators e K H len err) (hl : len ≤ len')
    (he : err ≤ err') :
    FindsGenerators e K H len' err' :=
  ⟨fun L hL => (h.length L hL).trans hl, (sub_le_sub_left he 1).trans h.pr⟩

/-- The distribution `K'` of lists of at most `len` strings is within `η` of `K`. -/
structure Replaces (K' K : PMF (List (V n))) (len : ℕ) (η : ℝ) : Prop where
  length : ∀ L ∈ K'.support, L.length ≤ len
  tv : K.totalVariation K' ≤ η

variable {e} in
theorem FindsGenerators.replace {K K' H len err η} (h : FindsGenerators e K H len err) (h' : Replaces K' K len η) :
    FindsGenerators e K' H len (err + η) :=
  ⟨h'.length, (sub_add_eq_sub_sub ..).trans_le (sub_le_iff_le_add.2
    (h.pr.trans ((K.pr_le_add_tv K' _).trans (add_le_add_right h'.tv _))))⟩

variable [Nonempty Z]

/-- The list is extended to the length `M`; the results for the further entries are not read. -/
theorem round_eq (ψ : V n × Z → ℂ) (φ : V m → Γ) {s : List (V n)} (hs : s.length ≤ M) :
    (round e c ψ φ (s.map e.symm)).map (List.map e) = (basisLaw e c ψ φ 1).bind fun B₁ =>
      (PMF.pi fun l : Fin M => basisLaw e c ψ φ (e.symm (s.getD l (e 1)))).map fun B =>
        (Strings.of e).next (fun z => e (φ z)) s B₁ (List.ofFn B) := by
  have le : (s.map e.symm).length ≤ M := List.length_map (as := s) _ ▸ hs
  have dropped : (PMF.pi fun l : Fin (s.map e.symm).length => basisLaw e c ψ φ (s.map e.symm)[l]) =
      (PMF.pi fun l : Fin M => basisLaw e c ψ φ (e.symm (s.getD l (e 1)))).map fun B l => B (l.castLE le) := by
    rw [PMF.map_pi_injective _ (Fin.castLE_injective le)]
    refine congrArg _ (funext fun l => ?_)
    have : l.1 < s.length := by simpa using l.2
    simp [this]
  rw [Stab.round, dropped]
  refine (PMF.map_bind ..).trans (congrArg _ (funext fun B₁ => ?_))
  refine (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun B => ?_)))
  simp only [Strings.next, Function.comp_def, List.map_append, List.reduceOption, List.map_filterMap, bottom,
    List.map_map, List.append_cancel_right_eq]
  rw [show s.zip (List.ofFn B) = List.ofFn fun l : Fin (s.map e.symm).length =>
    (e (s.map e.symm)[l], B (l.castLE le)) from List.ext_getElem (by simpa) (by simp)]
  simp [List.ofFn_eq_map, List.filterMap_map, lifted, Strings.of, Function.comp_def]

variable {μ : ℕ → ℕ} {Z : ℕ → Type} [∀ j, Fintype (Z j)] [∀ j, DecidableEq (Z j)] [∀ j, Nonempty (Z j)]
  {φ : ∀ j, V (μ j) → Γ} {ψ : ∀ j, V n × Z j → ℂ} {i : ℕ}

theorem map_lists_succ : (lists e c φ ψ (i + 1)).map (List.map e) = ((lists e c φ ψ i).map (List.map e)).bind
    fun s => (round e c (ψ i) (φ i) (s.map e.symm)).map (List.map e) := by
  rw [lists, PMF.map_bind, PMF.bind_map]
  simp [Function.comp_def]

theorem length_le_of_mem_map_lists {s : List (V n)} (hs : s ∈ ((lists e c φ ψ i).map (List.map e)).support) :
    s.length ≤ muBelow μ i := by
  obtain ⟨L, hL, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs
  simpa using length_le_of_mem_lists _ hL

end Stab

section
variable {Γ : Ctx} {ℓ k : Γ.ι → ℕ} {μ : Γ.ι → ℕ → ℕ}

theorem Poly.perpBasis_ofFn {o : ∀ i, Fin (k i) → V (ℓ i)} (hℓ : PolyU Γ ℓ) (hk : PBd Γ k) (ho : Poly Γ o) :
    Poly Γ fun i => perpBasis (ℓ i) (List.ofFn (o i)) :=
  .perpBasis_list hℓ (.ofFn_fun (ho.resize_small (.finPi hk (.bits hℓ.bd)) fun _ _ => trivial))

variable (hμ : PolyU (Γ.ext (fun _ => UnaryNumber) fun i l => l.n < ℓ i) fun p => μ p.1 p.2.1.n)
include hμ

private theorem PolyU.mu_at (hk : PolyU Γ k) (le : ∀ i, k i ≤ ℓ i) :
    PolyU (Γ.ext (fun _ => ℕ) fun i j => j ∈ Finset.range (k i)) fun p => μ p.1 p.2.1 := by poly

theorem PolyU.muBelow (hk : PolyU Γ k) (le : ∀ i, k i ≤ ℓ i) : PolyU Γ fun i => muBelow (μ i) (k i) :=
  Poly.finset_sum_un hk.finset_range (mu_at hμ hk le)

theorem PolyU.muBar (hℓ : PolyU Γ ℓ) : PolyU Γ fun i => muBar (ℓ i) (μ i) :=
  have sum := muBelow hμ hℓ fun _ => le_rfl
  .un_add (.of_le (hℓ.finset_range.finset_sup_nat (mu_at hμ hℓ fun _ => le_rfl).toPoly) sum
      fun _ => Finset.sup_le fun _ h => le_muBelow (Finset.mem_range.1 h))
    ((Poly.const 2).un_clog (((Poly.const 16).nat_mul hℓ.toPoly).nat_mul ((Poly.const 1).nat_add sum.toPoly)))

end

namespace Stab

variable {Q : QCtx} {n m : Q.par.ι → ℕ} {G : Q.all.ι → Type} [∀ j, Group (G j)] {e : ∀ j, G j ≃ V (n (Q.π j))}

/-- The map `φ` of a subquotient is computed, besides the operations on the strings. -/
structure Strings.FastOn (Q : QCtx) {n m : Q.par.ι → ℕ} (S : ∀ j, Strings (n (Q.π j)))
    (φ : ∀ j, V (m (Q.π j)) → V (n (Q.π j))) : Prop extends Fast Q S where
  /-- The number of generators is a parameter. -/
  gens : PolyU Q.par m
  map : Poly (Q.on fun j => V (m (Q.π j))) fun p => φ p.1 p.2.1

namespace Strings.FastOn

variable {S : ∀ j, Strings (n (Q.π j))} {φ : ∀ j, V (m (Q.π j)) → V (n (Q.π j))} (h : FastOn Q S φ)
include h

theorem weaken {α : Q.all.ι → Type} [∀ j, Enc (α j)] {P : ∀ j, α j → Prop} (hα : Small Q.all α P) :
    FastOn (Q.ext α P) (fun p => S p.1) fun p => φ p.1 := ⟨h.toFast.weaken hα, h.gens, h.map.le Ctx.Le.refl.ext.all⟩

theorem weakenPar {α : Q.par.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop} :
    FastOn (Q.extPar α P) (n := fun p => n p.1) (m := fun p => m p.1) (fun p => S p.1) fun p => φ p.1 :=
  ⟨h.toFast.weakenPar, h.gens.weaken, h.map.le Ctx.Le.refl.ext.all⟩

theorem next {s : ∀ j, List (V (n (Q.π j)))} {B₁ : ∀ j, List (V (m (Q.π j) + 1))}
    {B : ∀ j, List (List (V (m (Q.π j) + 1)))} (hs : Poly Q.all s) (h₁ : Poly Q.all B₁) (hB : Poly Q.all B) :
    Poly Q.all fun j => (S j).next (φ j) (s j) (B₁ j) (B j) := by
  poly [Strings.next, h.mul, h.map]

theorem lift {a : ∀ j, V (n (Q.π j))} (ha : Poly Q.all a) :
    FastOn Q (m := fun i => m i + 1) S fun j => (S j).lift (φ j) (a j) :=
  ⟨h.toFast, h.gens.un_succ, by poly [Strings.lift, h.mul, h.map]⟩

/-- The member `l` of a list that is extended by the neutral element. -/
theorem member {M : Q.par.ι → ℕ} {t : ∀ j, List (V (n (Q.π j)))} (ht : Poly Q.all t) :
    Poly (Q.round M).all fun p => (t p.1).getD p.2.1.n (S p.1).one :=
  (ht.weaken.list_getD (PolyU.toPoly .var) h.one.weaken).resize_small h.reg.weaken fun _ => trivial

end Strings.FastOn

namespace Computable

variable {ℓ : Q.par.ι → ℕ} {μ : Q.par.ι → ℕ → ℕ} {φ : ∀ j l, V (μ (Q.π j) l) → G j} (h : Computable Q e ℓ φ)
include h

/-- The subquotient `l` of the series. -/
theorem level : Strings.FastOn (Q.round ℓ) (n := fun p => n p.1) (m := fun p => μ p.1 p.2.1.n) (fun p => .of (e p.1))
    fun p z => e p.1 (φ p.1 p.2.1.n z) := ⟨h.coded.weakenPar, h.mu, h.phi⟩

theorem muBar : PolyU Q.par fun i => muBar (ℓ i) (μ i) := .muBar h.mu h.len

theorem muBelow : PolyU (Q.round ℓ).par fun p => muBelow (μ p.1) p.2.1.n :=
  .muBelow (Γ := (Q.round ℓ).par) (ℓ := fun p => ℓ p.1) (μ := fun p => μ p.1)
    (h.mu.feed (f := fun i (l : UnaryNumber) => UnaryNumber.mk (μ i l.n))
      (Δ := (Q.round ℓ).par.ext (fun _ => UnaryNumber) fun p l => l.n < ℓ p.1) (φ := fun p => p.1.1)
        Ctx.Le.refl.ext⁺ .var
      fun p => p.2.2) Poly.var.un_n fun p => p.2.2.le

end Computable

end Stab

end QL
