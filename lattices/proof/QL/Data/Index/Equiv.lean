/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Index.Tuple

/-! # Polynomial time: bijections -/

public section

namespace QL

/-! ## Bijections at an index -/

section
variable {Γ : Ctx} {J α β γ : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc (α i)] [∀ i, Enc (β i)]
  [∀ i, Enc (γ i)] {a : ∀ i, α i} {n m : Γ.ι → ℕ}

namespace Poly

@[poly] theorem id_apply (ha : Poly Γ a) : Poly Γ fun i => id (a i) := ha

@[poly] theorem comp_apply {δ ε : Γ.ι → Type} {φ : ∀ i, ε i → γ i} {ψ : ∀ i, δ i → ε i} {x : ∀ i, δ i}
    (h : Poly Γ fun i => φ i (ψ i (x i))) : Poly Γ fun i => (φ i ∘ ψ i) (x i) := h

@[poly] theorem fun_comp {δ : Γ.ι → Type} {φ : ∀ i, δ i → α i} {ψ : ∀ i, J i → δ i} (hJ : PolyEnum Γ J)
    (h : Poly (Γ.all J) fun p => φ p.1 (ψ p.1 p.2.1)) : Poly Γ fun i => φ i ∘ ψ i := lam hJ h

@[poly] theorem equiv_trans {δ ε : Γ.ι → Type} {e : ∀ i, δ i ≃ ε i} {e' : ∀ i, ε i ≃ β i} {x : ∀ i, δ i}
    (h : Poly Γ fun i => e' i (e i (x i))) : Poly Γ fun i => (e i).trans (e' i) (x i) := h

@[poly]
theorem equiv_swap [∀ i, DecidableEq (α i)] [∀ i, Enc.Injective (α i)] {b c : ∀ i, α i} (ha : Poly Γ a) (hb : Poly Γ b)
    (hc : Poly Γ c) : Poly Γ fun i => Equiv.swap (a i) (b i) (c i) := by poly [Equiv.swap_apply_def]

@[poly] theorem equiv_finCongr {e : ∀ i, n i = m i} {k : ∀ i, Fin (n i)} (h : Poly Γ k) :
    Poly Γ fun i => finCongr (e i) (k i) := h

@[poly] theorem equiv_revPerm {k : ∀ i, Fin (n i)} (hn : Poly Γ n) (h : Poly Γ k) :
    Poly Γ fun i => Fin.revPerm (k i) := hn.fin_rev h

end Poly

end

/-! ## Bijections as objects -/

section
variable {Γ : Ctx} {J K L : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enumeration (K i)]
  [∀ i, Enc (K i)] [∀ i, Enc (L i)]

theorem Small.perm (hJ : PolyEnum Γ J) : Small Γ (fun i => Equiv.Perm (J i)) fun _ _ => True :=
  .of_le ((PBd.const 2).mul hJ.leafCount) fun _ e _ => leafCount_perm_le e

namespace Poly

theorem equiv_coe {e : ∀ i, J i ≃ L i} (he : Poly Γ e) : Poly Γ fun i => ⇑(e i) := he

theorem equiv_of_coe {e : ∀ i, J i ≃ L i} (he : Poly Γ fun i => ⇑(e i)) : Poly Γ e := he

@[poly_fwd] theorem enum_of_equiv {e : ∀ i, J i ≃ L i} (he : Poly Γ e) : PolyEnum Γ J := he.equiv_coe.enum_of_fun

@[poly] theorem perm_one (hJ : PolyEnum Γ J) : Poly Γ fun i => (1 : Equiv.Perm (J i)) := equiv_of_coe (lam hJ var)

@[poly low] theorem equiv_apply [∀ i, Enc.Injective (J i)] {e : ∀ i, J i ≃ L i} {j : ∀ i, J i} (he : Poly Γ e)
    (hj : Poly Γ j) : Poly Γ fun i => e i (j i) := he.equiv_coe.app hj

@[poly] theorem equiv_trans' [∀ i, Enc.Injective (J i)] [∀ i, Enc.Injective (K i)] {e : ∀ i, J i ≃ K i}
    {e' : ∀ i, K i ≃ L i} (he : Poly Γ e) (he' : Poly Γ e') : Poly Γ fun i => (e i).trans (e' i) :=
  equiv_of_coe (lam he.enum_of_equiv (by poly))

@[poly] theorem equiv_symm' [∀ i, Enc.Injective (J i)] [∀ i, Enc.Injective (K i)] {e : ∀ i, J i ≃ K i}
    (hK : PolyEnum Γ K) (he : Poly Γ e) : Poly Γ fun i => (e i).symm := by
  classical
  have search : Poly (Γ.all K) fun p => (Enumeration.list : List (J p.1)).find? (e p.1 · = p.2.1) := by poly
  have found (p : (Γ.all K).ι) : ((Enumeration.list : List (J p.1)).find? (e p.1 · = p.2.1)).isSome := by
    simpa using ⟨(e p.1).symm p.2.1, by simp⟩
  refine equiv_of_coe (lam hK ((search.option_get (h := found)).congr fun p => ?_))
  exact (Equiv.eq_symm_apply _).2 (by simpa using List.find?_some (Option.some_get (found p)).symm)

end Poly

end

theorem Poly.fun_equiv {Γ : Ctx} {α J : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enumeration (J i)] [∀ i, Enc (J i)]
    {g : ∀ i, J i → α i} (h : Poly Γ g) : Poly Γ fun i k => g i (Enumeration.equiv _ k) :=
  of_ofFn <| h.values.congr fun i => by
    rw [← List.ofFn_get Enumeration.list, List.map_ofFn]
    rfl

end QL
