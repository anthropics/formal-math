/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Exchange.Flags.FlagsPoly
public import QL.P01.Eight.Isometry.Standard
import QL.P01.Exchange.Flags.Numbers
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Poly.Tactic.Enc.Derive
import QL.P01.Exchange.Flags.Lemma
import QL.P01.Adjoint.Chains.Series
import QL.Lattice.Euclid.Sub.Primitive

/-! # Isometries of `π`-lattices (Theorem 40.3) -/

public section

namespace QL.Exchange

open Matrix QL.Pair QL.Eight Alg Module
open scoped ENNReal Pointwise

/-! ## From generators of `O(L; 𝔭₁)` to isometries (Steps 1, 2 and 4 of the proof of Theorem 40.3) -/

section
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

open Classical in
/-- The output of Step 1 for the list `l`. -/
@[expose] noncomputable def extract (Λ : Submodule ℤ (ι → ℚ)) (Λ' : Submodule ℤ (ι' → ℚ))
    (l : List (Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ)) : Option (Matrix ι' ι ℚ) × List (Matrix ι ι ℚ) :=
  components Λ l (l.find? (Swaps Λ Λ' ·))

/-- What holds of every output in Theorem 40.3 (a), (c): the `φ` lies in `Φ`, the `α` in `P`. -/
@[expose]
def OneOk (Φ : Set (Matrix ι' ι ℚ)) (P : Subgroup (GL ι ℚ)) (o : Option (Matrix ι' ι ℚ) × List (Matrix ι ι ℚ)) : Prop :=
  (∀ φ ∈ o.1, φ ∈ Φ) ∧ AllIn o.2 P

/-- What holds with probability at least `1 - ε`. -/
@[expose]
def OneGood (Φ : Set (Matrix ι' ι ℚ)) (P : Subgroup (GL ι ℚ)) (o : Option (Matrix ι' ι ℚ) × List (Matrix ι ι ℚ)) :
    Prop :=
  (o.1 = none → Φ = ∅) ∧ Generates o.2 P

variable (S π : Matrix ι ι ℚ) (S' π' : Matrix ι' ι' ℚ) (Λ : Submodule ℤ (ι → ℚ)) (Λ' : Submodule ℤ (ι' → ℚ))

/-- What holds of every output in Theorem 40.3 (b). -/
structure AllOk (l : List (Submodule ℤ (ι → ℚ))) (o : List (Matrix ι' ι ℚ) × List (Matrix ι ι ℚ)) : Prop where
  isom : ∀ φ ∈ o.1, φ ∈ IsomPi S Λ π S' Λ' π'
  distinct : o.1.Pairwise fun φ φ' => l.map (act φ) ≠ l.map (act φ')
  mem : AllIn o.2 (flagGroup S Λ π l)

/-- What holds with probability at least `1 - ε`. -/
@[expose] def AllGood (l : List (Submodule ℤ (ι → ℚ))) (o : List (Matrix ι' ι ℚ) × List (Matrix ι ι ℚ)) : Prop :=
  Generates o.2 (flagGroup S Λ π l) ∧ Iso.Cosets (IsomPi S Λ π S' Λ' π') (flagGroup S Λ π l) o.1

/-- Schreier's lemma for index at most two: if `H` contains the Schreier generators, `H` and `H g₁` cover the group. -/
private theorem schreier {Γ : Type} [Group Γ] {H : Subgroup Γ} {s : Set Γ} {g₁ x : Γ}
    (hs : ∀ g ∈ s, g ∈ H ∧ g₁ * g * g₁⁻¹ ∈ H ∨ g * g₁⁻¹ ∈ H ∧ g₁ * g ∈ H) (hx : x ∈ Subgroup.closure s) :
    x ∈ H ∨ x * g₁⁻¹ ∈ H := by
  induction hx using Subgroup.closure_induction_right with
  | one => exact .inl H.one_mem
  | mul_right x _ g hg ih =>
    rcases ih with ih | ih <;> rcases hs g hg with ⟨a, b⟩ | ⟨a, b⟩
    exacts [.inl (H.mul_mem ih a), .inr (by simpa [mul_assoc] using H.mul_mem ih a),
      .inr (by simpa [mul_assoc] using H.mul_mem ih b), .inl (by simpa [mul_assoc] using H.mul_mem ih b)]
  | mul_inv_cancel x _ g hg ih =>
    rcases ih with ih | ih <;> rcases hs g hg with ⟨a, b⟩ | ⟨a, b⟩
    exacts [.inl (H.mul_mem ih (H.inv_mem a)), .inr (by simpa [mul_assoc] using H.mul_mem ih (H.inv_mem b)),
      .inr (by simpa [mul_assoc] using H.mul_mem ih (H.inv_mem b)),
      .inl (by simpa [mul_assoc] using H.mul_mem ih (H.inv_mem a))]

variable (ι') in
/-- The maps `α ⊕ α'` with `α ∈ C`. -/
private def lift (C : Subgroup (GL ι ℚ)) : Subgroup (GL (ι ⊕ ι') ℚ) where
  carrier := {g | ∃ a ∈ C, ∃ a' : GL ι' ℚ, g.1 = diag a.1 a'.1}
  one_mem' := ⟨1, C.one_mem, 1, fromBlocks_one.symm⟩
  mul_mem' := fun ⟨a, ha, a', e⟩ ⟨b, hb, b', e'⟩ => ⟨_, C.mul_mem ha hb, a' * b', by simp [e, e', fromBlocks_multiply]⟩
  inv_mem' := fun ⟨a, ha, a', e⟩ => ⟨_, C.inv_mem ha, a'⁻¹, Units.inv_eq_of_mul_eq_one_right (by
    rw [e, fromBlocks_multiply, a.mul_inv, a'.mul_inv]; simp)⟩

variable {S π S' π' Λ Λ'} {e : ℕ}

private theorem exists_unit (h : IsPi S Λ π e) {α} (hα : α ∈ IsomPi S Λ π S Λ π) : ∃ a : GL ι ℚ, a.1 = α :=
  have := h.lat
  let ⟨_, e, e'⟩ := hα.1.exists_inv h.posDef
  ⟨⟨α, _, e', e⟩, rfl⟩

omit [DecidableEq ι] [DecidableEq ι'] in
private theorem Swaps.mul {a b} (ha : Swaps Λ Λ' a) (hb : Swaps Λ Λ' b) : Keeps Λ (a * b) := by
  rw [Keeps, act_mul, hb.1, ha.2]

private theorem Swaps.inv {a : GL (ι ⊕ ι') ℚ} (ha : Swaps Λ Λ' a.1) : Swaps Λ Λ' a⁻¹.1 :=
  ⟨by rw [← ha.2, ← act_mul, a.inv_mul, act_one], by rw [← ha.1, ← act_mul, a.inv_mul, act_one]⟩

namespace Setting

variable {s : ℕ} {V : ℕ → Submodule ℤ (ι → ℚ)} {V' : ℕ → Submodule ℤ (ι' → ℚ)} {G : ℕ → Submodule ℤ (ι ⊕ ι' → ℚ)}
  (h : Setting S Λ π S' Λ' π' e s V V') (θ : ∀ i < s, Layer (V i) (V (i + 1)) ≃+ Layer (V' i) (V' (i + 1)))
  (hG : ∀ i hi, G i = link (θ i hi)) {P : Subgroup (GL ι ℚ)}
  (hP : ∀ α : GL ι ℚ, α ∈ P ↔ α.1 ∈ IsomPi S Λ π S Λ π ∧ (∀ i ≤ s, act α.1 (V i) = V i) ∧
    ∀ i < s, Induces α.1 (.refl (Layer (V i) (V (i + 1)))))
include h hG hP

local notation "𝔾" => OrthQ (diag S S') (osum Λ Λ') (omega π π') (shift (ring Λ π Λ' π') (filt π π' s V V' G) 1)

private theorem exists_diag {α} (hα : α ∈ P) : ∃ g ∈ 𝔾, g.1 = diag α.1 1 :=
  let ⟨isometry, maps, induces⟩ := (hP α).1 hα
  ((h.keeps_iff θ hG).2 ⟨_, isometry, 1, ⟨.one, by simp⟩, rfl, fun i hi => ⟨maps i hi, act_one _⟩,
    fun i hi => ⟨induces i hi, fun x => ⟨by simp, by simp⟩⟩⟩).1

private theorem diag_of_keeps {g} (hg : g ∈ 𝔾) (keeps : Keeps Λ g.1) : g ∈ lift ι' P := by
  obtain ⟨_, isometry, _, isometry', blocks, maps, induces⟩ := (h.keeps_iff θ hG).1 ⟨⟨g, hg, rfl⟩, keeps⟩
  obtain ⟨α, rfl⟩ := exists_unit h.left isometry
  obtain ⟨α', rfl⟩ := exists_unit h.right isometry'
  exact ⟨α, (hP α).2 ⟨isometry, fun i hi => (maps i hi).1, fun i hi => (induces i hi).1⟩, α', blocks⟩

/-- Step 2: `P` is the image of `G₀` under `α ⊕ α' ↦ α`. -/
private theorem image {α} : α ∈ P ↔ ∃ g ∈ 𝔾, Keeps Λ g.1 ∧ ∃ α', g.1 = diag α.1 α' := by
  refine ⟨fun hα => ?_, fun ⟨g, hg, k, _, e⟩ => ?_⟩
  · obtain ⟨g, hg, e⟩ := h.exists_diag θ hG hP hα
    exact ⟨g, hg, by rw [Keeps, e, act_diag, act_one, ((hP α).1 hα).1.1.onto], _, e⟩
  · obtain ⟨a, ha, _, e'⟩ := h.diag_of_keeps θ hG hP hg k
    exact Units.ext (fromBlocks_inj.1 (e'.symm.trans e)).1 ▸ ha

omit h hG hP in
/-- PAPER. Proof of Theorem 40.3: `G = O(L; 𝔭₁)` is a finite `2`-group by 35.3 (c). -/
theorem exists_twoGroup (h : Setting S Λ π S' Λ' π' e s V V')
    (θ : ∀ i < s, Layer (V i) (V (i + 1)) ≃+ Layer (V' i) (V' (i + 1))) (hG : ∀ i hi, G i = link (θ i hi)) :
    ∃ H : Subgroup (GL (ι ⊕ ι') ℚ), (H : Set _) = 𝔾 ∧ Finite H ∧ IsPGroup 2 H := by
  have := h.nonempty
  obtain ⟨hc, e, -⟩ := h.isChain θ hG
  obtain ⟨fin, two, -⟩ := (hc.setup (h.left.isPair h.right).1 le_rfl).embedding.1
  exact ⟨_, e ▸ rfl, fin, two⟩

/-- Step 2: hence so is the image `P` of `G₀`. -/
private theorem isPGroup : Finite P ∧ IsPGroup 2 P := by
  obtain ⟨H, e, fin, two⟩ := h.exists_twoGroup θ hG
  choose g hg _ α' e' using fun α : P => (h.image θ hG hP).1 α.2
  rw [← e] at hg
  refine ⟨@Finite.of_injective _ _ fin (fun α => ⟨g α, hg α⟩) fun α β eq => ?_, fun α => ?_⟩
  · have : (g α).1 = (g β).1 := congrArg (·.1.1) eq
    exact Subtype.ext (Units.ext (fromBlocks_inj.1 ((e' α).symm.trans (this.trans (e' β)))).1)
  · obtain ⟨k, hk⟩ := two ⟨g α, hg α⟩
    have : (g α).1 ^ 2 ^ k = 1 := by simpa using congrArg (·.1.1) hk
    rw [e', fromBlocks_diagonal_pow, ← fromBlocks_one, fromBlocks_inj] at this
    exact ⟨k, Subtype.ext (Units.ext (by simpa using this.1))⟩

variable {t : List (Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ)}

/-- The components of elements of `G₀`. -/
private theorem components (ht : ∀ x ∈ t, (∃ g ∈ 𝔾, g.1 = x) ∧ Keeps Λ x) : AllIn (t.map toBlocks₁₁) P ∧
    (∀ g : GL (ι ⊕ ι') ℚ, g.1 ∈ t → g ∈ lift ι' (.closure {α | α.1 ∈ t.map toBlocks₁₁})) ∧
    ((∀ g ∈ 𝔾, ∀ α : GL ι ℚ, g.1 = diag α.1 1 → g ∈ lift ι' (.closure {α | α.1 ∈ t.map toBlocks₁₁})) →
      Generates (t.map toBlocks₁₁) P) := by
  have key (x) (hx : x ∈ t) : ∃ a ∈ P, ∃ a' : GL ι' ℚ, x = diag a.1 a'.1 := by
    obtain ⟨⟨g, hg, rfl⟩, k⟩ := ht x hx
    exact h.diag_of_keeps θ hG hP hg k
  have all : AllIn (t.map toBlocks₁₁) P := List.forall_mem_map.2 fun x hx =>
    let ⟨a, ha, _, e⟩ := key x hx
    ⟨a, ha, by simp [e]⟩
  refine ⟨all, fun g hg => ?_,
    fun H => congrArg _ (le_antisymm ((Subgroup.closure_le _).2 fun α hα => ?_) fun α hα => ?_)⟩
  · obtain ⟨a, -, a', e⟩ := key _ hg
    exact ⟨a, Subgroup.subset_closure (List.mem_map.2 ⟨_, hg, by simp [e]⟩), a', e⟩
  · obtain ⟨a, ha, e⟩ := all _ hα
    exact Units.ext e ▸ ha
  · obtain ⟨g, hg, e⟩ := h.exists_diag θ hG hP hα
    obtain ⟨a, ha, _, e'⟩ := H g hg α e
    exact Units.ext (fromBlocks_inj.1 (e'.symm.trans e)).1 ▸ ha

omit hP in
/-- `G` is a group, and each of its elements maps `Λ` onto itself or interchanges `Λ` and `Λ'`. -/
private theorem exists_group : ∃ K : Subgroup (GL (ι ⊕ ι') ℚ), (∀ {g}, g ∈ K ↔ g ∈ 𝔾) ∧
    ∀ {g}, g ∈ K → Xor (Keeps Λ g.1) (Swaps Λ Λ' g.1) := by
  have := h.nonempty
  obtain ⟨chain, first, -⟩ := h.isChain θ hG
  exact ⟨orthQ (h.left.isPair h.right).1 (omega π π') chain.isNil.mul_le, by rw [← first]; exact .rfl,
    fun hg => keeps_or_swaps h.left hg.1⟩

variable {Φ : Set (Matrix ι' ι ℚ)} (hΦ : ∀ φ, φ ∈ Φ ↔ φ ∈ IsomPi S Λ π S' Λ' π' ∧
  (∀ i ≤ s, act φ (V i) = V' i) ∧ ∀ i hi, Induces φ (θ i hi))
include hΦ

/-- Step 2, if no member of the list interchanges `Λ` and `Λ'`: then no element of the group that it generates does. -/
private theorem extract_none (ht : AllIn t 𝔾) (none_swaps : ∀ x ∈ t, ¬Swaps Λ Λ' x) :
    OneOk Φ P (none, t.map toBlocks₁₁) ∧ (Generates t 𝔾 → OneGood Φ P (none, t.map toBlocks₁₁)) := by
  have := h.nonempty
  have := h.right.lat
  obtain ⟨K, hK, xor⟩ := h.exists_group θ hG
  obtain ⟨all_in, lifted, generates⟩ := h.components θ hG hP (t := t) fun x hx => by
    obtain ⟨g, hg, rfl⟩ := ht x hx
    exact ⟨⟨g, hg, rfl⟩, (xor (hK.2 hg)).or.resolve_right (none_swaps _ hx)⟩
  refine ⟨⟨nofun, all_in⟩, fun gen => ?_⟩
  have le (g) (hg : g ∈ 𝔾) := (Subgroup.closure_le _).2 lifted (gen.ge hg)
  refine ⟨fun _ => Set.eq_empty_of_forall_notMem fun φ hφ => ?_, generates fun g hg _ _ => le g hg⟩
  obtain ⟨isometry, maps, induces⟩ := (hΦ φ).1 hφ
  obtain ⟨ψ, left_inv, right_inv⟩ := isometry.1.exists_inv h.left.posDef
  have back (i) (hi : i ≤ s) : act ψ (V' i) = V i := by rw [← maps i hi, ← act_mul, left_inv, act_one]
  obtain ⟨⟨g, hg, crossed⟩, -⟩ := (h.swaps_iff θ hG).2 ⟨φ, isometry, ψ, IsomPi.inv isometry left_inv right_inv, rfl,
    fun i hi => ⟨maps i hi, back i hi⟩, fun i hi => ⟨induces i hi, (induces i hi).symm (back i hi.le) right_inv⟩⟩
  obtain ⟨α, -, _, diagonal⟩ := le g hg
  exact α.ne_zero (fromBlocks_inj.1 (diagonal.symm.trans crossed)).1

open Classical in
/-- Step 2, if the member `g₁` interchanges `Λ` and `Λ'`: Schreier's lemma gives generators of `G₀`. -/
private theorem extract_some (ht : AllIn t 𝔾) {g₁ : GL (ι ⊕ ι') ℚ} (mem : g₁ ∈ 𝔾) (swaps : Swaps Λ Λ' g₁.1) :
    let kept := t.flatMap fun g => if Keeps Λ g then [g, g₁.1 * g * g₁⁻¹.1] else [g * g₁⁻¹.1, g₁.1 * g]
    OneOk Φ P (some g₁.1.toBlocks₂₁, kept.map toBlocks₁₁) ∧
      (Generates t 𝔾 → OneGood Φ P (some g₁.1.toBlocks₂₁, kept.map toBlocks₁₁)) := by
  intro kept
  have := h.nonempty
  obtain ⟨K, hK, xor⟩ := h.exists_group θ hG
  obtain ⟨φ, hφ, ψ, -, crossed, maps, induces⟩ := (h.swaps_iff θ hG).1 ⟨⟨g₁, mem, rfl⟩, swaps⟩
  have first := hK.2 mem
  obtain ⟨all_in, lifted, generates⟩ := h.components θ hG hP (t := kept) fun x hx => by
    obtain ⟨_, hy, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨g, hg, rfl⟩ := ht _ hy
    have member := hK.2 hg
    split_ifs at hx with keeps <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl
    · exact ⟨⟨g, hg, rfl⟩, keeps⟩
    · refine ⟨⟨_, hK.1 (K.mul_mem (K.mul_mem first member) (K.inv_mem first)), rfl⟩,
        Swaps.mul ((xor (K.mul_mem first member)).or.resolve_left fun product_keeps => ?_) swaps.inv⟩
      rw [Keeps, Units.val_mul, act_mul, keeps] at product_keeps
      exact (xor first).resolve_left (·.2 swaps) |>.2 product_keeps
    · exact ⟨⟨_, hK.1 (K.mul_mem member (K.inv_mem first)), rfl⟩,
        ((xor member).or.resolve_left keeps).mul swaps.inv⟩
    · exact ⟨⟨_, hK.1 (K.mul_mem first member), rfl⟩, swaps.mul ((xor member).or.resolve_left keeps)⟩
  refine ⟨⟨?_, all_in⟩, fun gen => ⟨nofun, generates fun g hg α diagonal => ?_⟩⟩
  · rintro _ ⟨⟩
    exact (hΦ _).2 (by simpa [crossed] using ⟨hφ, fun i hi => (maps i hi).1, fun i hi => (induces i hi).1⟩)
  have generator {x y : GL (ι ⊕ ι') ℚ} (hx : x.1 ∈ t)
      (hy : y.1 ∈ if Keeps Λ x.1 then [x.1, g₁.1 * x.1 * g₁⁻¹.1] else [x.1 * g₁⁻¹.1, g₁.1 * x.1]) :=
    lifted y (List.mem_flatMap.2 ⟨_, hx, hy⟩)
  refine (schreier (g₁ := g₁) (fun x hx => ?_) (gen.ge hg)).resolve_right fun ⟨_, _, _, product⟩ => ?_
  · by_cases keeps : Keeps Λ x.1
    · exact .inl ⟨generator hx (by simp [keeps]), generator hx (by simp [keeps])⟩
    · exact .inr ⟨generator hx (by simp [keeps]), generator hx (by simp [keeps])⟩
  · rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul, diagonal, crossed, fromBlocks_multiply, fromBlocks_inj] at product
    exact α.ne_zero (by simpa using product.1)

/-- Step 2. -/
private theorem extract {H : Set (GL (ι ⊕ ι') ℚ)}
    (hH : H = OrthQ (diag S S') (osum Λ Λ') (omega π π') (chain (ring Λ π Λ' π') (filt π π' s V V' G) 0))
    (ht : AllIn t H) :
    OneOk Φ P (extract Λ Λ' t) ∧ (Generates t H → OneGood Φ P (extract Λ Λ' t)) := by
  obtain ⟨-, first, -⟩ := h.isChain θ hG
  rw [first] at hH
  subst hH
  unfold Exchange.extract Exchange.components
  split
  next none_swaps =>
    exact h.extract_none θ hG hP hΦ ht fun x hx => by simpa using List.find?_eq_none.1 none_swaps x hx
  next g₁ found =>
    obtain ⟨g₁, mem, rfl⟩ := ht g₁ (List.mem_of_find?_eq_some found)
    rw [← coe_units_inv]
    exact h.extract_some θ hG hP hΦ ht mem (by simpa using List.find?_some found)

end Setting

variable {l : List (Submodule ℤ (ι → ℚ))} {l' : List (Submodule ℤ (ι' → ℚ))} {g : List (Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ)}

private theorem mem_flagGroup_iff_map {α : GL ι ℚ} :
    α ∈ flagGroup S Λ π l ↔ α.1 ∈ IsomPi S Λ π S Λ π ∧ l.map (act α.1) = l := by
  conv_rhs => rw [← l.map_id, List.map_map, List.map_inj_left]
  rfl

/-- The elements of `P` induce the identity on the `V_i / V_(i+1)`, as these groups have order two. -/
private theorem mem_flagGroup (hl : IsFlag Λ π l) (α : GL ι ℚ) : α ∈ flagGroup S Λ π l ↔
    α.1 ∈ IsomPi S Λ π S Λ π ∧ (∀ i ≤ corank Λ π, act α.1 (nth l i) = nth l i) ∧
      ∀ i < corank Λ π, Induces α.1 (.refl (Layer (nth l i) (nth l (i + 1)))) := by
  rw [mem_flagGroup_iff_map, map_act_eq hl.length hl.length]
  exact and_congr_right fun _ => (and_iff_left_of_imp fun maps i hi => induces_of_index_two (hl.index i hi)
    (maps i hi.le) (maps _ hi) (mulVec_injective_of_isUnit α.isUnit)).symm

omit [DecidableEq ι] [DecidableEq ι'] in
private theorem act_short {φ} (hφ : φ ∈ IsomPi S Λ π S' Λ' π') (i : ℕ) : act φ (short π Λ i) = short π' Λ' i := by
  unfold short
  split_ifs
  exacts [hφ.1.onto, IsomPi.act_act hφ]

private theorem mem_residueGroup (α : GL ι ℚ) : α ∈ residueGroup S Λ π ↔
    α.1 ∈ IsomPi S Λ π S Λ π ∧ (∀ i ≤ 1, act α.1 (short π Λ i) = short π Λ i) ∧
      ∀ i < 1, Induces α.1 (.refl (Layer (short π Λ i) (short π Λ (i + 1)))) :=
  ⟨fun h => ⟨h.1, fun i _ => act_short h.1 i, fun | 0, _ => h.2⟩, fun h => ⟨h.1, h.2.2 0 one_pos⟩⟩

section
variable [Nonempty ι] (h : IsPi S Λ π e) (h' : IsPi S' Λ' π' e)
include h

private theorem isSeq_short : IsSeq Λ π 1 (short π Λ) :=
  ⟨rfl, fun | 0, _ => lt_of_le_not_ge h.act_le fun le => (Nat.one_lt_two_pow_iff.2
    (Nat.ne_of_gt h.corank_pos)).ne' (h.relIndex_eq.symm.trans (index_eq_one_iff.2 le)), rfl⟩

/-- Theorem 40.3 (a), first sentence. -/
theorem isPGroup_flagGroup (hl : IsFlag Λ π l) : Finite (flagGroup S Λ π l) ∧ IsPGroup 2 (flagGroup S Λ π l) :=
  Setting.isPGroup ⟨h, h, hl.seq, hl.seq, h.corank_pos⟩ (fun _ _ => .refl _) (G := fun _ => link (.refl _))
    (fun _ _ => rfl) (mem_flagGroup hl)

/-- Theorem 40.3 (c), first sentence. -/
theorem isPGroup_residueGroup : Finite (residueGroup S Λ π) ∧ IsPGroup 2 (residueGroup S Λ π) :=
  Setting.isPGroup ⟨h, h, isSeq_short h, isSeq_short h, le_rfl⟩ (fun _ _ => .refl _) (G := fun _ => link (.refl _))
    (fun _ _ => rfl) mem_residueGroup

include h'

theorem setting_flag (hu : corank Λ π = corank Λ' π') (hl : IsFlag Λ π l) (hl' : IsFlag Λ' π' l') :
    Setting S Λ π S' Λ' π' e (corank Λ π) (nth l) (nth l') :=
  ⟨h, h', hl.seq, hu ▸ hl'.seq, h.corank_pos⟩

theorem setting_short [Nonempty ι'] : Setting S Λ π S' Λ' π' e 1 (short π Λ) (short π' Λ') :=
  ⟨h, h', isSeq_short h, isSeq_short h', le_rfl⟩

/-- Step 2 for part (a). -/
theorem extract_flag [Enumeration ι] [Enumeration ι'] (hu : corank Λ π = corank Λ' π') (hl : IsFlag Λ π l)
    (hl' : IsFlag Λ' π' l') {G : Set (GL (ι ⊕ ι') ℚ)} (hG : G = OrthQ (diag S S') (osum Λ Λ') (omega π π')
      (chain (ring Λ π Λ' π') (filt π π' (corank Λ π) (nth l) (nth l') (flagLink l l')) 0)) (hg : AllIn g G) :
    OneOk (flagIsoms S π S' π' Λ Λ' l l') (flagGroup S Λ π l) (extract Λ Λ' g) ∧
      (Generates g G → OneGood (flagIsoms S π S' π' Λ Λ' l l') (flagGroup S Λ π l) (extract Λ Λ' g)) := by
  choose θ hθ induces using fun i hi => exists_link_eq hu hl hl' (i := i) hi
  refine (setting_flag h h' hu hl hl').extract θ hθ (mem_flagGroup hl) (fun φ => and_congr_right fun hφ => ?_) hG hg
  rw [map_act_eq hl.length (hu ▸ hl'.length)]
  exact (and_iff_left_of_imp fun maps i hi => induces i hi φ (maps i hi.le) (maps _ hi) (h.injective h' hφ)).symm

/-- Step 2 for part (c). -/
theorem extract_residue [Nonempty ι'] {T : Matrix ι' ι ℚ} {θ : Layer Λ (act π Λ) ≃+ Layer Λ' (act π' Λ')}
    (hT : Induces T θ) {G : Set (GL (ι ⊕ ι') ℚ)} (hG : G = OrthQ (diag S S') (osum Λ Λ') (omega π π')
      (chain (ring Λ π Λ' π') (filt π π' 1 (short π Λ) (short π' Λ') fun _ => residueLink Λ Λ' π' T) 0))
    (hg : AllIn g G) :
    OneOk (residueIsoms S π S' π' Λ Λ' θ) (residueGroup S Λ π) (extract Λ Λ' g) ∧
      (Generates g G → OneGood (residueIsoms S π S' π' Λ Λ' θ) (residueGroup S Λ π) (extract Λ Λ' g)) :=
  (setting_short h h').extract (fun | 0, _ => θ) (fun | 0, _ => residueLink_eq hT) mem_residueGroup
    (Φ := residueIsoms S π S' π' Λ Λ' θ)
    (fun _ => ⟨fun h => ⟨h.1, fun i _ => act_short h.1 i, fun | 0, _ => h.2⟩, fun h => ⟨h.1, h.2.2 0 one_pos⟩⟩) hG hg

omit [Nonempty ι] in
/-- Step 4: if every flag that is the image of `(V_i)` under an isometry is the image under some `φ_i`. -/
theorem AllOk.cosets {o} (ho : AllOk S π S' π' Λ Λ' l o)
    (all : ∀ φ ∈ IsomPi S Λ π S' Λ' π', ∃ φ' ∈ o.1, l.map (act φ') = l.map (act φ)) :
    Iso.Cosets (IsomPi S Λ π S' Λ' π') (flagGroup S Λ π l) o.1 := by
  intro φ hφ
  obtain ⟨φ', listed, same_flag⟩ := all φ hφ
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 listed
  have := h'.lat
  obtain ⟨ψ, left_inv, right_inv⟩ := (ho.isom _ listed).1.exists_inv h.posDef
  have hα := IsomPi.mul (IsomPi.inv (ho.isom _ listed) left_inv right_inv) hφ
  obtain ⟨α, quotient⟩ := exists_unit h hα
  have mul (X : Matrix ι ι' ℚ) (Y) : l.map (act (X * Y)) = (l.map (act Y)).map (act X) := by simp [act_mul]
  have hP : α ∈ flagGroup S Λ π l := mem_flagGroup_iff_map.2 ⟨quotient ▸ hα, by
    rw [quotient, mul, ← same_flag, ← mul, left_inv, funext act_one, List.map_id']⟩
  refine ⟨(i, ⟨α, hP⟩), ?_, ?_⟩
  · change φ = o.1.get i * α.1
    rw [quotient, ← Matrix.mul_assoc, right_inv, Matrix.one_mul]
  · rintro ⟨j, β, hβ⟩ rfl
    have distinct := List.pairwise_iff_get.1 ho.distinct
    have same_image : l.map (act (o.1.get i)) = l.map (act (o.1.get j)) :=
      same_flag.trans (List.map_congr_left fun V hV => by rw [act_mul, hβ.2 V hV]; rfl)
    obtain rfl : j = i := le_antisymm (not_lt.1 fun lt => distinct _ _ lt same_image)
      (not_lt.1 fun lt => distinct _ _ lt same_image.symm)
    refine Prod.ext rfl (Subtype.ext (Units.ext ?_))
    change β.1 = α.1
    rw [quotient, ← Matrix.mul_assoc]
    exact (Matrix.one_mul _).symm.trans (congrArg (· * β.1) left_inv.symm)

end

/-! ### Isometries and involutions of `Λ ⊥ Λ'`: two claims of the running text (Sections 31 and 40) -/

variable {φ : Matrix ι' ι ℚ} {ψ : Matrix ι ι' ℚ}

omit [DecidableEq ι] [DecidableEq ι'] in
private theorem exists_eq_cross [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] {g} (swaps : Swaps Λ Λ' g) :
    ∃ φ ψ, g = cross φ ψ := by
  obtain ⟨a, ψ, φ, d, rfl⟩ : ∃ a b c d, g = fromBlocks a b c d := ⟨_, _, _, _, g.fromBlocks_toBlocks.symm⟩
  obtain rfl : a = 0 := ext_of_lattice (L := Λ) fun x hx => by
    simpa [fromBlocks_mulVec] using (swaps.1.le (mulVec_mem_act (x := Sum.elim x 0) ⟨hx, rfl⟩)).1
  obtain rfl : d = 0 := ext_of_lattice (L := Λ') fun x hx => by
    simpa [fromBlocks_mulVec] using (swaps.2.le (mulVec_mem_act (x := Sum.elim 0 x) ⟨rfl, hx⟩)).2
  exact ⟨φ, ψ, rfl⟩

/-- PAPER. Section 40: isometries `φ` correspond to the involutions `(x, x') ↦ (φ⁻¹ x', φ x)` that interchange `Λ` and
`Λ'`. -/
theorem bijOn_cross (hS : S.PosDef) [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] :
    Set.BijOn (fun φ => cross φ (S⁻¹ * φᵀ * S')) {φ | IsIsometry S Λ S' Λ' φ}
      {g | IsIsometry (diag S S') (osum Λ Λ') (diag S S') (osum Λ Λ') g ∧ g * g = 1 ∧ Swaps Λ Λ' g} := by
  refine ⟨fun φ hφ => ?_, fun φ _ φ' _ same => (fromBlocks_inj.1 same).2.2.1, fun g ⟨isometry, involution, swaps⟩ => ?_⟩
  · obtain ⟨left_inv, right_inv⟩ := hφ.adjoint_inv hS
    have hψ : IsIsometry S' Λ' S Λ (S⁻¹ * φᵀ * S') := hφ.inv left_inv right_inv
    beta_reduce
    generalize S⁻¹ * φᵀ * S' = ψ at *
    refine ⟨⟨?_, by rw [act_cross, hφ.onto, hψ.onto]⟩, ?_, swaps_cross hφ.onto hψ.onto⟩ <;>
      simp [fromBlocks_transpose, fromBlocks_multiply, hφ.form, hψ.form, left_inv, right_inv]
  · obtain ⟨φ, ψ, rfl⟩ := exists_eq_cross swaps
    have form : φᵀ * S' * φ = S := by
      simpa [fromBlocks_transpose, fromBlocks_multiply] using congrArg toBlocks₁₁ isometry.form
    have left_inv : ψ * φ = 1 := by
      simpa [fromBlocks_multiply, ← fromBlocks_one] using congrArg toBlocks₁₁ involution
    have hφ : IsIsometry S Λ S' Λ' φ := ⟨form, (osum_inj.1 ((act_cross φ ψ).symm.trans isometry.onto)).2⟩
    refine ⟨φ, hφ, congrArg (cross φ) ?_⟩
    rw [← Matrix.one_mul (_ * S'), ← left_inv, Matrix.mul_assoc ψ, (hφ.adjoint_inv hS).2, Matrix.mul_one]

/-- PAPER. Section 31.3: the involution of `φ` lies in `O(L; 𝔭₁)` if and only if `φ` maps the flag of `Λ` to that of
`Λ'`. -/
theorem cross_mem_orthQ_iff [Nonempty ι] (h : IsPi S Λ π e) (h' : IsPi S' Λ' π' e)
    (hu : corank Λ π = corank Λ' π') (hl : IsFlag Λ π l) (hl' : IsFlag Λ' π' l') (hφ : φ ∈ IsomPi S Λ π S' Λ' π')
    (e₁ : ψ * φ = 1) (e₂ : φ * ψ = 1) :
    cross φ ψ ∈ Units.val '' OrthQ (diag S S') (osum Λ Λ') (omega π π')
      (shift (ring Λ π Λ' π') (filt π π' (corank Λ π) (nth l) (nth l') (flagLink l l')) 1) ↔ l.map (act φ) = l' := by
  choose θ hθ induces using fun i hi => exists_link_eq hu hl hl' (i := i) hi
  have hψ : ψ ∈ IsomPi S' Λ' π' S Λ π := IsomPi.inv hφ e₁ e₂
  rw [← and_iff_left (a := _ ∈ _) (swaps_cross hφ.1.onto hψ.1.onto), (setting_flag h h' hu hl hl').swaps_iff θ hθ,
    map_act_eq hl.length (hu ▸ hl'.length)]
  constructor
  · rintro ⟨φ', -, ψ', -, same, maps, -⟩ i hi
    obtain rfl : φ = φ' := (fromBlocks_inj.1 same).2.2.1
    exact (maps i hi).1
  · intro maps
    have maps_back i (hi : i ≤ corank Λ π) : act ψ (nth l' i) = nth l i := by rw [← maps i hi, ← act_mul, e₁, act_one]
    refine ⟨φ, hφ, ψ, hψ, rfl, fun i hi => ⟨maps i hi, maps_back i hi⟩, fun i hi => ?_⟩
    have induces_θ : Induces φ (θ i hi) := induces i hi φ (maps i hi.le) (maps _ hi) (h.injective h' hφ)
    exact ⟨induces_θ, induces_θ.symm (maps_back i hi.le) e₂⟩

end

/-! ## The algorithm -/

@[fields] noncomputable instance : Enc PiQuery :=
  ⟨fun q => enc (UnaryNumber.mk q.m, q.S, q.Λ, q.π, q.S', q.Λ', q.π', q.e, q.flag, q.ε)⟩
@[fields] noncomputable instance : Enc FlagQuery := ⟨fun q => enc (q.toPiQuery, q.flag')⟩
@[fields] noncomputable instance : Enc ResidueQuery := ⟨fun q => enc (q.toPiQuery, q.T)⟩

namespace PiQuery

variable (q : PiQuery)

/-- `L` and the ring, on which the size of the circuits depends. -/
noncomputable abbrev prepared : q.Lat × q.Group := (q.sum, q.ring)

/-- `π_L` with its powers. -/
abbrev Turns : Type := Matrix (Fin q.m ⊕ Fin q.m) (Fin q.m ⊕ Fin q.m) ℚ ×
  List (Matrix (Fin q.m ⊕ Fin q.m) (Fin q.m ⊕ Fin q.m) ℚ × Matrix (Fin q.m ⊕ Fin q.m) (Fin q.m ⊕ Fin q.m) ℚ)

instance : Enc q.Turns := inferInstance

/-- What every round of Step 4 reads: `π' Λ'`, `π_L` and its powers, the Gram matrix of `L`, `Ω` and the probability of
failure. -/
noncomputable abbrev fixed :=
  (act q.π' q.Λ', ((diag q.π q.π', turns (diag q.π q.π') q.u q.e) : q.Turns), q.gram, omegaList q.π q.π',
    q.ε / (2 * flagBound q.u))

/-- What Proposition 39.3 says of its output. -/
abbrev IsHull (x : q.Hull) : Prop := HullOk q.gram q.sum q.sum x

variable (d : Ladder q.m)

/-- `j₀` -/
abbrev depth : ℕ := Nat.clog 2 (2 * d.s * q.e)

/-- `𝔮_j` -/
abbrev term : ℕ → q.Group := chain q.ring (filt q.π q.π' d.s d.V d.V' d.G)

/-- The chain that Step 1 computes … -/
abbrev terms : q.Chain := q.chainFrom q.ring (q.period d)

/-- … is `𝔮_0, …, 𝔮_(j₀)`. -/
theorem terms_eq {d : Ladder q.m} (hs : 1 ≤ d.s) : q.terms d = (List.range (q.depth d + 1)).map (q.term d) := by
  simp only [terms, chainFrom, List.length_map, List.length_range, ← filt_eq_act hs]

/-- `L` and the ring are recorded before the call. -/
theorem out_common {S : Interface} {t : ∀ x, Alg S (hullSig.Answer x)} {ans p} (h : (q.common.subst t).Out ans p) :
    p.1 = (q.sum, q.ring) ∧ (t (q.hullCall q.sum)).Out ans p.2 := by
  obtain ⟨_, sum, _, ring, _, hull, rfl⟩ := h
  obtain rfl := out_step.1 sum
  exact ⟨congrArg _ (out_step.1 ring), hull⟩

/-- The hypotheses of Lemma 40.2. -/
structure Fits : Prop where
  setting : Setting q.S q.Λ q.π q.S' q.Λ' q.π' q.e d.s d.V d.V'
  le : d.s ≤ q.m
  link : ∀ i < d.s, ∃ θ : Layer (d.V i) (d.V (i + 1)) ≃+ Layer (d.V' i) (d.V' (i + 1)), d.G i = link θ

end PiQuery

/-- The oracle for part (b). -/
@[expose, reducible] def isomsSig : Interface := ⟨PiQuery, fun q => All q.m⟩

/-- The queries come with `L` and the ring; in part (b) also with what every round reads. -/
@[instance_reducible] noncomputable instance : InterfaceCode flagSig := .holding flagSig fun q => enc q.prepared
@[instance_reducible] noncomputable instance : InterfaceCode residueSig := .holding residueSig fun q => enc q.prepared
@[instance_reducible] noncomputable instance : InterfaceCode isomsSig :=
  .holding isomsSig fun q => enc (q.prepared, q.fixed)

/-- Theorem 40.3 (a). Steps: `T₁ + W T₀`; space: `T₁`. -/
@[expose] def flagTask : Task flagSig where
  Valid q := q.Valid ∧ IsFlag q.Λ' q.π' q.flag'
  Ok q := OneOk (flagIsoms q.S q.π q.S' q.π' q.Λ q.Λ' q.flag q.flag') (flagGroup q.S q.Λ q.π q.flag)
  Good q := OneGood (flagIsoms q.S q.π q.S' q.π' q.Λ q.Λ' q.flag q.flag') (flagGroup q.S q.Λ q.π q.flag)
  eps q := q.ε

/-- Theorem 40.3 (b). Steps: `T₁ + 2^(u(u+1)/2) W T₀`; space: `T₁`. -/
@[expose] def isomsTask : Task isomsSig where
  Valid q := q.Valid
  Ok q := AllOk q.S q.π q.S' q.π' q.Λ q.Λ' q.flag
  Good q := AllGood q.S q.π q.S' q.π' q.Λ q.Λ' q.flag
  eps q := q.ε

/-- Theorem 40.3 (c). Steps: `T₁ + D^lg(m² e) T₀`; space: `T₁`. -/
@[expose] def residueTask : Task residueSig where
  Valid q := q.Valid ∧ ∃ θ : Layer q.Λ (act q.π q.Λ) ≃+ Layer q.Λ' (act q.π' q.Λ'), Induces q.T θ
  Ok q o := ∀ θ, Induces q.T θ → OneOk (residueIsoms q.S q.π q.S' q.π' q.Λ q.Λ' θ) (residueGroup q.S q.Λ q.π) o
  Good q o := ∀ θ, Induces q.T θ → OneGood (residueIsoms q.S q.π q.S' q.π' q.Λ q.Λ' θ) (residueGroup q.S q.Λ q.π) o
  eps q := q.ε

namespace PiQuery.Valid

variable {q : PiQuery} (h : q.Valid)
include h

theorem nonempty : Nonempty (Fin q.m) := ⟨⟨0, h.pos⟩⟩

/-- The input of Proposition 39.3 in Step 1. -/
theorem hullIn : hullTask.Valid (q.hullCall q.sum) :=
  have := h.nonempty
  ⟨(h.left.isPair h.right).1, (h.left.isPair h.right).2, (SmallEps.half h.eps)⟩

/-- The number that replaces `ε / 2` in Step 4. -/
theorem smallEps_flag : SmallEps (q.ε / (2 * flagBound q.u)) := by
  have : (1 : ℚ) ≤ flagBound q.u := by exact_mod_cast Nat.one_le_two_pow
  exact ⟨div_pos h.eps.1 (by positivity), (div_le_self h.eps.1.le (by linarith)).trans h.eps.2⟩

theorem fits_flag {l'} (hl' : IsFlag q.Λ' q.π' l') : q.Fits (q.flagLadder l') :=
  have := h.nonempty
  ⟨setting_flag h.left h.right h.corank h.flag hl', h.left.corank_le.trans_eq (Fintype.card_fin _),
    fun _ hi => (exists_link_eq h.corank h.flag hl' hi).imp fun _ => And.left⟩

theorem fits_residue {T} {θ : Layer q.Λ (act q.π q.Λ) ≃+ Layer q.Λ' (act q.π' q.Λ')} (hT : Induces T θ) :
    q.Fits (q.residueLadder T) :=
  have := h.nonempty
  ⟨setting_short h.left h.right, h.pos, fun | 0, _ => ⟨θ, residueLink_eq hT⟩⟩

/-- The input of Theorem 39.6 in Step 1; `2^j₀ < 4 s e ≤ 4 m²`. -/
theorem anyIn {d} (hd : q.Fits d) {x} (hx : q.IsHull x) {ε} (hε : SmallEps ε) :
    anyTask.Valid (q.anyCall q.sum (q.terms d) x ε) := by
  change AnyIn q.gram q.sum (omegaList q.π q.π') (q.terms d) x.1 x.2.2 ε
  rw [q.terms_eq hd.setting.one_le]
  choose θ hθ using hd.link
  refine ⟨hx.isHull, endStr_omegaList q.π q.π' ▸ valid_omega, by simp, ?_, ?_, hx.isFrame_self.2, hε⟩ <;>
    rw [List.length_map, List.length_range, Nat.add_sub_cancel]
  · rw [endStr_omegaList]
    exact (hd.setting.isChain θ hθ).1.congr fun j hj => List.getD_map_range _ (Nat.lt_succ_of_le hj) _
  · rw [Fintype.card_sum, Fintype.card_fin]
    exact (two_pow_clog_lt_sq hd.setting.one_le hd.le h.left.one_le h.le).le.trans (by gcongr; omega)

end PiQuery.Valid

/-! ### The output -/

/-- Every output of `t` satisfies `Ok`, and `Good` fails with probability at most `ε`. -/
private def Keep {β : Type} (t : Alg anySig β) (Ok Good : β → Prop) (ε : ℚ) : Prop :=
  t.Sure anyTask.ans Ok ∧ t.prob anyTask.laws (¬Good ·) ≤ .ofReal ε

private theorem Keep.mono {β : Type} {t : Alg anySig β} {Ok Good Ok' Good' ε} (h : Keep t Ok Good ε)
    (e : ∀ b, Ok b → Ok' b ∧ (Good b → Good' b)) : Keep t Ok' Good' ε :=
  ⟨h.1.mono fun b o => (e b o).1,
    (prob_mono fun b o => mt (e b (h.1 b (o.mono fun _ _ => Task.ans_of_laws))).2).trans h.2⟩

namespace PiQuery

variable {q : PiQuery}

/-- The algorithm of Proposition 39.3 and what follows fail with probability at most `ε / 2` each. -/
private theorem Valid.keep_bind (h : q.Valid) {β : Type} {t : Option q.Hull → Alg anySig β} {Ok Good}
    (failed : (t none).Sure anyTask.ans Ok) (found : ∀ x, q.IsHull x → Keep (t (some x)) Ok Good (q.ε / 2)) :
    let u : Alg Gen β := (ask (S := hullSig) (q.hullCall q.sum)).inl.bind fun o => (t o).inr
    u.Sure (hullTask.ans.add anyTask.ans) Ok ∧ u.prob (hullTask.laws.add anyTask.laws) (¬Good ·) ≤ .ofReal q.ε := by
  refine ⟨.bind (.inl (hullTask.sure_ask h.hullIn)) ?_,
    (prob_bind_le (prob_inl.trans_le (prob_ask_hull h.hullIn)) ?_).trans_eq (SmallEps.ofReal_half h.eps)⟩
  · rintro (_ | x) hx b o
    exacts [failed b (out_inr.1 o), (found x (hx x rfl)).1 b (out_inr.1 o)]
  · rintro (_ | x) o n
    · exact (n rfl).elim
    · exact prob_inr.trans_le (found x (Task.ans_of_laws (T := hullTask) (out_inl.1 o) h.hullIn x rfl)).2

private theorem Valid.keep_stage (h : q.Valid) {d} (hd : q.Fits d) {x} (hx : q.IsHull x) {ε} (hε : SmallEps ε) {Ok Good}
    (e : ∀ g, AllIn g (OrthQ q.gram q.sum (omega q.π q.π') (q.term d 0)) → Ok (extract q.Λ q.Λ' g) ∧
      (Generates g (OrthQ q.gram q.sum (omega q.π q.π') (q.term d 0)) → Good (extract q.Λ q.Λ' g))) :
    Keep (q.stage q.sum (q.terms d) (some x) ε) Ok Good ε := by
  have valid := h.anyIn hd hx hε
  rw [← List.getD_map_range (q.term d) (Nat.succ_pos (q.depth d)) ⊥, ← q.terms_eq hd.setting.one_le,
    ← endStr_omegaList] at e
  exact ⟨(anyTask.sure_ask valid).bind fun g hg => .step_bind (.step (e g hg).1),
    (prob_mono (ans := anyTask.laws.ans) (t := ask (S := anySig) (q.anyCall q.sum (q.terms d) x ε)) fun g o =>
      mt (e g (Task.ans_of_laws o valid)).2).trans (anyTask.prob_ask valid)⟩

private theorem Valid.keep_flagStage (h : q.Valid) {x} (hx : q.IsHull x) {ε} (hε : SmallEps ε) {l'}
    (hl' : IsFlag q.Λ' q.π' l') : Keep (q.stage q.sum (q.terms (q.flagLadder l')) (some x) ε)
      (OneOk (flagIsoms q.S q.π q.S' q.π' q.Λ q.Λ' q.flag l') (flagGroup q.S q.Λ q.π q.flag))
      (OneGood (flagIsoms q.S q.π q.S' q.π' q.Λ q.Λ' q.flag l') (flagGroup q.S q.Λ q.π q.flag)) ε :=
  have := h.nonempty
  h.keep_stage (h.fits_flag hl') hx hε fun _ => extract_flag h.left h.right h.corank h.flag hl' rfl

private theorem sure_failed {c ε ans} : (q.stage q.sum c none ε).Sure ans (· = (none, [])) :=
  .bind (P := (· = [])) (.pure rfl) fun _ e => e ▸ .step_bind (.step rfl)

private theorem oneOk_nil {Φ P} {b : One q.m} (e : b = (none, [])) : OneOk Φ P b := e ▸ ⟨nofun, nofun⟩

/-- The isometries that map the given flag to the flag with the number `c`. -/
private abbrev toFlag (q : PiQuery) (c : ℕ) := flagIsoms q.S q.π q.S' q.π' q.Λ q.Λ' q.flag (flagOf q.Λ' q.π' c)

private theorem Valid.keep_round (h : q.Valid) {x} (hx : q.IsHull x) (c) : Keep (q.round (q.sum, q.ring) (some x) c)
    (OneOk (q.toFlag c) (flagGroup q.S q.Λ q.π q.flag)) (OneGood (q.toFlag c) (flagGroup q.S q.Λ q.π q.flag))
    (q.ε / (2 * flagBound q.u)) :=
  have stage := h.keep_flagStage hx h.smallEps_flag (isFlag_flagOf h.right c)
  ⟨.step_bind (.step_bind (.step_bind stage.1)), stage.2⟩

/-- Step 4: as `∏_(i ≤ u) (2^i - 1) < 2^(u(u+1)/2)`, the executions fail with probability at most `ε / 2` in all. -/
private theorem Valid.sum_rounds (h : q.Valid) :
    ∑ _ ∈ .range (flagCount q.u), ENNReal.ofReal (q.ε / (2 * flagBound q.u) : ℚ) ≤ .ofReal (q.ε / 2 : ℚ) := by
  have := h.nonempty
  have pos := h.smallEps_flag.1
  have lt : (flagCount q.u : ℚ) < flagBound q.u := Nat.cast_lt.2 (flagCount_lt_flagBound h.left.corank_pos)
  have ne : (flagBound q.u : ℚ) ≠ 0 := by simp [flagBound]
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => Rat.cast_nonneg.2 pos.le, ← Rat.cast_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  exact ENNReal.ofReal_le_ofReal (Rat.cast_le.2 ((mul_le_mul_of_nonneg_right lt.le pos.le).trans_eq (by field_simp)))

/-- Step 4: the lists that are put together from the results for all flags. -/
private theorem Valid.gather (h : q.Valid) {r : List (One q.m)} (len : r.length = flagCount q.u)
    (ok : ∀ c (hc : c < r.length), OneOk (q.toFlag c) (flagGroup q.S q.Λ q.π q.flag) r[c]) :
    AllOk q.S q.π q.S' q.π' q.Λ q.Λ' q.flag (gather r) ∧
      ((∀ c (hc : c < r.length), OneGood (q.toFlag c) (flagGroup q.S q.Λ q.π q.flag) r[c]) →
        AllGood q.S q.π q.S' q.π' q.Λ q.Λ' q.flag (gather r)) := by
  have all : AllOk q.S q.π q.S' q.π' q.Λ q.Λ' q.flag (Exchange.gather r) := by
    refine ⟨fun φ hφ => ?_,
      List.pairwise_filterMap.2 (List.pairwise_iff_getElem.2 fun i j hi hj lt φ hφ φ' hφ' e => ?_),
      fun α hα => ?_⟩
    · obtain ⟨_, hb, e⟩ := List.mem_filterMap.1 hφ
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hb
      exact ((ok c hc).1 φ e).1
    · have same : flagOf q.Λ' q.π' j = flagOf q.Λ' q.π' i :=
        ((ok j hj).1 φ' hφ').2.symm.trans (e.symm.trans ((ok i hi).1 φ hφ).2)
      rw [len, h.corank] at hi hj
      exact lt.ne ((existsUnique_flagOf h.right (isFlag_flagOf h.right i)).unique ⟨hi, rfl⟩ ⟨hj, same⟩)
    · obtain ⟨_, hb, e⟩ := List.mem_flatMap.1 hα
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hb
      exact (ok c hc).2 α e
  refine ⟨all, fun good => ⟨?_, AllOk.cosets h.left h.right all fun φ hφ => ?_⟩⟩
  · have first : 0 < r.length := len ▸ flagCount_pos
    exact Set.Subset.antisymm ((Subgroup.closure_le _).2 fun _ hg => have ⟨_, hx, e⟩ := all.mem _ hg; Units.ext e ▸ hx)
      ((good 0 first).2.ge.trans (Subgroup.closure_mono fun _ hg => List.mem_flatMap.2 ⟨_, List.getElem_mem first, hg⟩))
  · obtain ⟨c, hc, image⟩ := (existsUnique_flagOf h.right (h.flag.map h.left h.right hφ)).exists
    rw [← h.corank, ← len] at hc
    obtain ⟨φ', e⟩ := Option.ne_none_iff_exists'.1 fun n => ((good c hc).1 n).subset ⟨hφ, image.symm⟩
    exact ⟨φ', List.mem_filterMap.2 ⟨_, List.getElem_mem hc, e⟩, ((ok c hc).1 φ' e).2.trans image⟩

end PiQuery

/-- Theorem 40.3 (a): the output. -/
theorem implements_reduction :
    flagTask.Implements (hullTask.ans.add anyTask.ans) (hullTask.laws.add anyTask.laws) reduction :=
  have key q (h : flagTask.Valid q) := h.1.keep_bind (Ok := flagTask.Ok q) (Good := flagTask.Good q)
    (PiQuery.sure_failed.mono fun _ => PiQuery.oneOk_nil) fun _ hx => h.1.keep_flagStage hx (SmallEps.half h.1.eps) h.2
  ⟨fun q h => .step_bind (.step_bind (.step_bind (.step_bind (key q h).1))), fun q h => (key q h).2⟩

/-- Theorem 40.3 (b): the output. -/
theorem implements_isometries :
    isomsTask.Implements (hullTask.ans.add anyTask.ans) (hullTask.laws.add anyTask.laws) isometries := by
  have failed (q : PiQuery) :
      (collect (q.count none) (q.round (q.sum, q.ring) none)).Sure anyTask.ans (isomsTask.Ok q <| gather ·) :=
    (Sure.collect (P := ⊤) nofun).mono fun r hr => List.length_eq_zero_iff.1 hr.1 ▸ ⟨nofun, .nil, nofun⟩
  have found (q : PiQuery) (h : q.Valid) x (hx : q.IsHull x) :
      Keep (collect (q.count (some x)) (q.round (q.sum, q.ring) (some x))) (isomsTask.Ok q <| gather ·)
        (isomsTask.Good q <| gather ·) (q.ε / 2) := by
    have sure := Sure.collect (n := flagCount q.u) fun c _ => (h.keep_round hx c).1
    have union := prob_collect_le_sum (n := flagCount q.u) fun c _ => (h.keep_round hx c).2
    exact Keep.mono ⟨sure, union.trans h.sum_rounds⟩ fun _ o => h.gather o.1 o.2
  have key (q : PiQuery) (h : q.Valid) :=
    h.keep_bind (t := fun o => collect (q.count o) (q.round (q.sum, q.ring) o)) (failed q) (found q h)
  refine ⟨fun q h => ?_, fun q h => (key q h).2⟩
  rintro _ ⟨r, ⟨⟨_, o⟩, first, rest⟩, rfl⟩
  obtain ⟨rfl, hull⟩ := q.out_common first
  exact (key q h).1 r ⟨o, hull, rest⟩

/-- Theorem 40.3 (c): the output. -/
theorem implements_residue :
    residueTask.Implements (hullTask.ans.add anyTask.ans) (hullTask.laws.add anyTask.laws) residue :=
  have key q (h : residueTask.Valid q) :=
    have ⟨valid, _, hθ⟩ := h
    have := valid.nonempty
    valid.keep_bind (Ok := residueTask.Ok q) (Good := residueTask.Good q)
      (PiQuery.sure_failed.mono fun _ e _ _ => PiQuery.oneOk_nil e) fun _ hx =>
        valid.keep_stage (valid.fits_residue hθ) hx (SmallEps.half valid.eps) fun _ hg =>
        ⟨fun _ t => (extract_residue valid.left valid.right t rfl hg).1, fun g _ t =>
          (extract_residue valid.left valid.right t rfl hg).2 g⟩
  ⟨fun q h => .step_bind (.step_bind (.step_bind (.step_bind (key q h).1))), fun q h => (key q h).2⟩

namespace PiQuery

private theorem events_stage (q : PiQuery) (L c o ε) (𝓛 : Laws anySig) : (q.stage L c o ε).events 𝓛 ≤ 1 := by
  cases o
  exacts [zero_le, events_ask 𝓛 _]

theorem events_single (q : PiQuery) (d) (𝓛 : Laws Gen) : (q.single d).events 𝓛 ≤ (1 + 1 : ℕ) := by
  rw [Nat.cast_add, Nat.cast_one]
  exact wp_bind_le (t := (ask (S := hullSig) (q.hullCall q.sum)).inl) (𝓛.good 1)
    ((wp_inl _).trans_le (events_ask (fun x => 𝓛 (.inl x)) _))
    fun _ _ => (wp_inr _).trans_le (q.events_stage _ _ _ _ fun x => 𝓛 (.inr x))

theorem events_round (q : PiQuery) (r o c) (𝓛 : Laws anySig) : (q.round r o c).events 𝓛 ≤ (1 : ℕ) :=
  (q.events_stage _ _ o _ 𝓛).trans_eq Nat.cast_one.symm

/-! ### The steps between the calls -/

variable {Γ : Ctx} {q : Γ.ι → PiQuery} (hq : Poly Γ q) (valid : ∀ i, (q i).Valid)

include hq valid

/-- The number `u` is read off the length of the given flag. -/
@[poly] theorem un_u : PolyU Γ fun i => (q i).u :=
  ((poly_flag hq).un_length.un_pred.congr fun i => congrArg (UnaryNumber.mk ·.pred) (valid i).flag.length).resize_small
    (.un (polyU_m hq).bd) fun i => (valid i).left.corank_le.trans_eq (Fintype.card_fin _)

private theorem un_e : PolyU Γ fun i => (q i).e := .of_le (by poly) (polyU_m hq) (valid · |>.le)

theorem poly_bound : Poly Γ fun i => flagBound (q i).u := by poly

theorem poly_sum : Poly Γ fun i => (q i).sum :=
  Exchange.poly_sum (poly_π hq) (poly_π' hq) (by poly) (by poly) (by poly) (valid · |>.left.lat) (valid · |>.right.lat)

private theorem poly_flagPeriod (turn : Poly Γ fun i => diag (q i).π (q i).π')
    {l' : ∀ i, List (Submodule ℤ (Fin (q i).m → ℚ))} (hl' : Poly Γ l')
    (flag : ∀ i, IsFlag (q i).Λ' (q i).π' (l' i)) : Poly Γ fun i => (q i).period ((q i).flagLadder (l' i)) := by
  have rank := PolyEnum.fin (polyU_m hq)
  have fits i := (valid i).fits_flag (flag i)
  exact poly_period (by poly) (by poly) (by poly) (by poly) turn (un_u hq valid) (fits · |>.setting)
    (fits · |>.link) (by poly) (by poly) (poly_flagLink rank.weaken rank.weaken (poly_flag hq).weaken hl'.weaken .var
      (fun _ => (valid _).left) (fun _ => (valid _).right) (fun _ => (valid _).corank) (fun _ => (valid _).flag)
      (fun _ => flag _) (·.2.2))

/-- In part (c) the list consists of `F_0 = L` and `F_1`. -/
private theorem poly_residuePeriod {T : ∀ i, Matrix (Fin (q i).m) (Fin (q i).m) ℚ} (hT : Poly Γ T)
    (fits : ∀ i, (q i).Fits ((q i).residueLadder (T i))) (sum : Poly Γ fun i => (q i).sum) :
    Poly Γ fun i => (q i).period ((q i).residueLadder (T i)) :=
  have link := poly_residueLink (.fin (polyU_m hq)) sum (poly_Λ' hq) (poly_π' hq) hT (valid · |>.left.lat.fg)
    (valid · |>.right)
  resize_period (by poly) (by poly) (by poly) (by poly) (by poly) (.un_const 1) (fits · |>.setting) (fits · |>.link)
    ((sum.cons (link.cons .nil)).congr fun _ => by simp [List.range_succ, filt, short])

omit valid in
theorem poly_hullCall (sum : Poly Γ fun i => (q i).sum) : Poly Γ fun i => (q i).hullCall (q i).sum :=
  HullQuery.poly_of (by poly) sum sum (by poly)

private theorem poly_prepared_of (hΩ : Poly Γ fun i => omegaList (q i).π (q i).π') :
    Poly Γ fun i => (q i).prepared := by
  have sum := poly_sum hq valid
  exact sum.mk (poly_ring_of (poly_Λ hq) (poly_π hq) (poly_Λ' hq) (poly_π' hq) (by poly) (valid · |>.left.lat)
    (valid · |>.right.lat) sum hΩ)

theorem poly_prepared : Poly Γ fun i => (q i).prepared :=
  poly_prepared_of hq valid (poly_omegaList (poly_π hq) (poly_π' hq) (by poly))

theorem poly_preparedAll : Poly Γ fun i => ((q i).prepared, (q i).fixed) := by
  have turn : Poly Γ fun i => diag (q i).π (q i).π' := by poly
  have lists := poly_omegaList (poly_π hq) (poly_π' hq) turn
  have powers := poly_turns turn (un_u hq valid) (un_e hq valid) fun i =>
    have := (valid i).nonempty; ⟨(valid i).left.corank_pos, (valid i).left.one_le⟩
  exact (poly_prepared_of hq valid lists).mk ((poly_act_pi (poly_Λ' hq) (poly_π' hq) (valid · |>.right)).mk
    ((turn.mk powers).mk (.mk (by poly) (lists.mk (by poly [poly_bound hq valid])))))

omit valid in
/-- The number `s` is read off the length of the list. -/
private theorem un_steps {d : ∀ i, Ladder (q i).m} (period : Poly Γ fun i => (q i).period (d i))
    (fits : ∀ i, (q i).Fits (d i)) : PolyU Γ fun i => (d i).s :=
  ((period.un_length.un_div (.const 2)).congr fun _ => by simp).resize_small (.un (polyU_m hq).bd) (fits · |>.le)

private theorem poly_terms (turn : Poly Γ fun i => diag (q i).π (q i).π') {d : ∀ i, Ladder (q i).m}
    (powers : Poly Γ fun i => turns (diag (q i).π (q i).π') (d i).s (q i).e) (ring : Poly Γ fun i => (q i).ring)
    (period : Poly Γ fun i => (q i).period (d i)) (fits : ∀ i, (q i).Fits (d i)) :
    Poly Γ fun i => (q i).terms (d i) :=
  (poly_chain (by poly) (by poly) (by poly) (by poly) turn (un_steps hq period fits) (fun i => (fits i).setting)
    (fun i => (fits i).link) period ring (un_e hq valid) powers).congr
      fun i => ((q i).terms_eq (fits i).setting.one_le).symm

private theorem feas_stage (c : ℕ) (form : Poly Γ fun i => (q i).gram) (sum : Poly Γ fun i => (q i).sum)
    (maps : Poly Γ fun i => omegaList (q i).π (q i).π') {d : ∀ i, Ladder (q i).m}
    (terms : Poly Γ fun i => (q i).terms (d i)) (fits : ∀ i, (q i).Fits (d i)) {o : ∀ i, Option (q i).Hull}
    {ε : Γ.ι → ℚ} (ho : Poly Γ o) (hε : Poly Γ ε) (hull : ∀ i, ∀ x ∈ o i, (q i).IsHull x)
    (small : ∀ i, SmallEps (ε i)) :
    Feas Γ (fun _ => anyTask.small c) fun i => (q i).stage (q i).sum ((q i).terms (d i)) (o i) (ε i) := by
  have rank := PolyEnum.fin (polyU_m hq)
  have list : Feas Γ (fun _ => anyTask.small c) fun i => (q i).elements (q i).sum ((q i).terms (d i)) (o i) (ε i) := by
    refine .congr (.optionCases (t := fun _ => .pure [])
      (f := fun i x => (q i).elements (q i).sum ((q i).terms (d i)) (some x) (ε i)) ho (.pure .nil)
      (Task.feas_ask ?_ fun p => (valid _).anyIn (fits _) (hull _ _ p.2.2) (small _))) fun i => by cases o i <;> rfl
    exact AnyQuery.poly_of form.weaken sum.weaken maps.weaken terms.weaken Poly.var.fst Poly.var.snd.snd hε.weaken
  have isometries i : ((q i).elements (q i).sum ((q i).terms (d i)) (o i) (ε i)).Sure (anyTask.small c)
      (AllIn · (OrthE (q i).gram (q i).sum (omega (q i).π (q i).π'))) := by
    have any := fun y e => (valid i).anyIn (fits i) (hull i y e) (small i)
    generalize o i = o at any
    obtain _ | y := o
    exacts [.pure nofun, fun g hg x hx =>
      have ⟨u, hu, e⟩ := (hg (any y rfl)).1 x hx; ⟨u, endStr_omegaList (q i).π (q i).π' ▸ hu.1, e⟩]
  have block i g hg x hx :=
    have := (valid i).nonempty
    have ⟨_, hu, e⟩ := isometries i g hg x hx
    e ▸ sides_iff_block (valid i).left hu
  refine list.bind (.bind (.step _ ?_) (.step _ ?_))
  · exact poly_swap rank.weaken .var fun p x hx => (block _ _ p.2.2 x hx).1
  have bits : PBd Γ fun i => 10 * leafCount (q i).sum + 5 * leafCount (q i).gram := by poly
  have low := (Small.like (poly_π hq) (.rat bits bits)).mono (P' := fun i A => Ht _ A)
    fun _ _ h j k => ⟨h.den_le j k, h.abs_le j k⟩
  refine (poly_components rank.weaken⁺ rank.weaken⁺ (.weaken .var) ?_ .var).resize_small
    (low.weaken.weaken.option.prod (low.weaken.weaken.list ((PBd.const 2).mul (.length (.weaken .var))))) ?_
  · exact fun p x hx => (block _ _ p.1.2.2 x hx).2
  rintro ⟨⟨i, g, hg⟩, g₁, found⟩
  have pair := (valid i).hullIn.pair
  have := pair.latL
  refine ht_components (H := Orth (q i).gram (q i).sum) (fun u hu => ?_)
    (fun x hx => (isometries i g hg x hx).imp fun _ => .imp_left And.left) fun x hx =>
    List.mem_of_find?_eq_some ((out_step.1 found).symm.trans hx)
  exact (IsIsometry.ht hu pair.posDef (near_std (q i).sum) (near_std (q i).sum)).mono (by dsimp only; omega)

/-- One round of Step 4. -/
theorem feas_round (c : ℕ) {o : ∀ i, Option (q i).Hull} {n : Γ.ι → ℕ} (sum : Poly Γ fun i => (q i).sum)
    (ring : Poly Γ fun i => (q i).ring) (fixed : Poly Γ fun i => (q i).fixed) (ho : Poly Γ o)
    (hn : Poly Γ n) (hull : ∀ i, ∀ x ∈ o i, (q i).IsHull x) :
    Feas Γ (fun _ => anyTask.small c) fun i => (q i).round ((q i).sum, (q i).ring) (o i) (n i) := by
  have turn := fixed.snd.fst.fst
  have powers := fixed.snd.fst.snd
  have call := fixed.snd.snd
  have flag i := isFlag_flagOf (valid i).right (n i)
  have fits i := (valid i).fits_flag (flag i)
  refine .step_share (poly_flagOf_of (.fin (polyU_m hq)) (poly_Λ' hq) fixed.fst
    ((un_u hq valid).congr fun i => congrArg UnaryNumber.mk (valid i).corank) hn (valid · |>.right)
    (small_near (poly_π' hq).enum_of_matrix (poly_Λ' hq) (valid · |>.right.lat) (.const 1))) fun number => ?_
  refine .step_share (poly_flagPeriod hq.weaken (fun _ => valid _) turn.weaken number fun _ => flag _)
    fun period => ?_
  refine .step_share (poly_terms hq.weaken⁺ (fun _ => valid _) turn.weaken⁺ powers.weaken⁺ ring.weaken⁺ period
    fun _ => fits _) fun terms => ?_
  exact feas_stage hq.weaken⁺ (fun _ => valid _) c call.fst.weaken⁺ sum.weaken⁺ call.snd.fst.weaken⁺ terms
    (fun _ => fits _) ho.weaken⁺ call.snd.snd.weaken⁺ (fun _ => hull _) fun _ => (valid _).smallEps_flag

/-- Step 1; the list `F_0, …, F_(2s-1)` is formed after `L`. -/
private theorem feas_single (c c' : ℕ) (known : Poly Γ fun i => (q i).prepared) {d : ∀ i, Ladder (q i).m}
    (period : ∀ {P}, let Δ := Γ.ext (fun i => (q i).Lat) P
      (Poly Δ fun p => (q p.1).sum) → Poly Δ fun p => (q p.1).period (d p.1)) (fits : ∀ i, (q i).Fits (d i)) :
    Feas Γ (fun _ => (hullTask.small c).add (anyTask.small c')) fun i => (q i).single (d i) := by
  refine .step_share known.fst fun sum => ?_
  refine .step_share known.snd.weaken fun ring => ?_
  refine .step_share (period sum).weaken fun period => ?_
  refine .step_share (poly_terms hq.weaken⁺ (fun _ => valid _) (by poly) (poly_turns (by poly)
    (un_steps hq.weaken⁺ period fun _ => fits _) (un_e hq valid).weaken⁺
    fun _ => ⟨(fits _).setting.one_le, (valid _).left.one_le⟩) ring.weaken period fun _ => fits _) fun terms => ?_
  refine .bind (.inl (Task.feas_ask (poly_hullCall hq.weaken⁺ sum.weaken⁺) fun _ => (valid _).hullIn)) (.inr ?_)
  exact feas_stage hq.weaken⁺ (fun _ => valid _) c' (by poly) sum.weaken⁺ (by poly [poly_omegaList]) terms.weaken
    (fun _ => fits _) .var (by poly)
    (fun p => (out_inl.1 p.2.2 (valid _).hullIn).1) fun _ => SmallEps.half (valid _).eps

end PiQuery

variable {Γ : Ctx}

/-- Theorem 40.3 (a): the steps between the calls. -/
theorem feas_reduction (c c' : ℕ) {q : Γ.ι → FlagQuery} (hq : Poly Γ q) (valid : ∀ i, flagTask.Valid (q i))
    (known : Poly Γ fun i => (q i).prepared) :
    Feas Γ (fun _ => (hullTask.small c).add (anyTask.small c')) fun i => reduction (q i) :=
  have hp := FlagQuery.poly_toPiQuery hq
  PiQuery.feas_single hp (valid · |>.1) c c' known
    (fun _ => PiQuery.poly_flagPeriod hp.weaken (valid ·.1 |>.1) (by poly) (FlagQuery.poly_flag' hq).weaken
      (valid ·.1 |>.2))
    fun i => (valid i).1.fits_flag (valid i).2

/-- Theorem 40.3 (c): the steps between the calls. -/
theorem feas_residue (c c' : ℕ) {q : Γ.ι → ResidueQuery} (hq : Poly Γ q) (valid : ∀ i, residueTask.Valid (q i))
    (known : Poly Γ fun i => (q i).prepared) :
    Feas Γ (fun _ => (hullTask.small c).add (anyTask.small c')) fun i => residue (q i) :=
  have hp := ResidueQuery.poly_toPiQuery hq
  have fits i : (q i).Fits ((q i).residueLadder (q i).T) := (valid i).2.elim fun _ => (valid i).1.fits_residue
  PiQuery.feas_single hp (valid · |>.1) c c' known
    (PiQuery.poly_residuePeriod hp.weaken (valid ·.1 |>.1) (ResidueQuery.poly_T hq).weaken (fits ·.1)) fits

end QL.Exchange
