/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.GroupTheory.PGroup
import QL.Comb.Fun
public import QL.Quantum.Built.Simon.Fourier
public import QL.P01.Stab.Conversion.Layer
import QL.LinAlg.Echelon.Reduced
import QL.Num.ZMod.Basic

/-! # Generators from preparation circuits (32.13 to 32.15)

The indices start at `0`: `μ j`, `φ j`, `ψ j` and `δ j` are `μ_(j+1)`, `φ_(j+1)`, `𝒰_(j+1) |0⟩` and `δ_(j+1)` of the
paper. The algorithm is given by the distribution of its output, with the measurements as printed. -/

public section

namespace QL.Stab

open Crypto Crypto.Quantum QL.Ket QL.Sieve F2

variable {Γ : Type} [Group Γ] {n ℓ : ℕ} {μ : ℕ → ℕ}

/-! ## Series; the algorithm -/

/-- PAPER. Definition 32.13: a group with such a series is a finite `2`-group. -/
theorem IsSeries.isPGroup {S : ℕ → Subgroup Γ} {φ : ∀ j, V (μ j) → Γ} (h : IsSeries ℓ μ S φ) :
    Finite Γ ∧ IsPGroup 2 Γ := by
  have key : ∀ i ≤ ℓ, (S (ℓ - i) : Set Γ).Finite ∧ ∀ g ∈ S (ℓ - i), g ^ 2 ^ i = 1 := fun i hi => by
    induction i with
    | zero => simp [h.bot]
    | succ i ih =>
      obtain ⟨fin, pow⟩ := ih (by omega)
      have lay := h.layer (ℓ - (i + 1)) (by omega)
      rw [show ℓ - (i + 1) + 1 = ℓ - i by omega] at lay
      refine ⟨((Set.finite_range (φ (ℓ - (i + 1)))).image2 (· * ·) fin).subset fun a ha => ?_, fun a ha => ?_⟩
      · obtain ⟨z, hz⟩ := lay.onto a ha
        exact ⟨_, ⟨z, rfl⟩, _, hz, by simp⟩
      · rw [pow_succ', pow_mul]
        exact pow _ (lay.sq_mem ha)
  obtain ⟨fin, pow⟩ := key ℓ le_rfl
  rw [Nat.sub_self, h.top] at fin pow
  exact ⟨Set.finite_univ_iff.1 fin, fun g => ⟨ℓ, pow g trivial⟩⟩

section
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- `ψ = 𝒰 |0⟩` for a preparation circuit `𝒰` for `K` with error `δ`; the first factor is the distinguished group
register. -/
abbrev Prepares (e : Γ ≃ V n) (K : Subgroup Γ) (δ : ℝ) (ψ : V n × Z → ℂ) : Prop := Within ((regular e).beside Z) K δ ψ

variable [Nonempty Z] (e : Γ ≃ V n) {m : ℕ}

/-- Item 1 for one `g`, with `c` outcomes of Fourier sampling on the group register: the basis of `𝒵'_g` in reduced row
echelon form. -/
@[expose] noncomputable def basisLaw (c : ℕ) (ψ : V n × Z → ℂ) (φ : V m → Γ) (g : Γ) : PMF (List (V (m + 1))) :=
  (PMF.pi fun _ : Fin c => fourierLaw ((regular e).beside Z) (liftMap φ g) ψ).map fun o => perpBasis _ (List.ofFn o)

/-- `φ(z) g` for the vector `(1, z)` of the basis `B`, if there is one. -/
@[expose] def lifted (φ : V m → Γ) (g : Γ) (B : List (V (m + 1))) : Option Γ :=
  (B.find? fun v => v 0 = 1).map fun v => φ (Fin.tail v) * g

/-- The `φ(z)` for the vectors `(0, z)` of the basis `B`. -/
@[expose]
def bottom (φ : V m → Γ) (B : List (V (m + 1))) : List Γ := (B.filter fun v => v 0 = 0).map fun v => φ (Fin.tail v)

/-- Items 1 and 2 for one `i`: from `𝓛_(i-1)` to `𝓛_i`. -/
@[expose] noncomputable def round (c : ℕ) (ψ : V n × Z → ℂ) (φ : V m → Γ) (L : List Γ) : PMF (List Γ) := do
  let B₁ ← basisLaw e c ψ φ 1
  let B ← PMF.pi fun l : Fin L.length => basisLaw e c ψ φ L[l]
  return (List.ofFn fun l : Fin L.length => lifted φ L[l] (B l)).reduceOption ++ bottom φ B₁

end

variable {Z : ℕ → Type} [∀ j, Fintype (Z j)] [∀ j, DecidableEq (Z j)] [∀ j, Nonempty (Z j)] (e : Γ ≃ V n)

/-- The list `𝓛_i`. -/
@[expose] noncomputable def lists (c : ℕ) (φ : ∀ j, V (μ j) → Γ) (ψ : ∀ j, V n × Z j → ℂ) : ℕ → PMF (List Γ)
  | 0 => .pure []
  | i + 1 => (lists c φ ψ i).bind (round e c (ψ i) (φ i))

/-- The distribution of the output of Algorithm 32.14. -/
@[expose] noncomputable def find (ℓ : ℕ) (φ : ∀ j, V (μ j) → Γ) (ψ : ∀ j, V n × Z j → ℂ) : PMF (List Γ) :=
  lists e (muBar ℓ μ) φ ψ ℓ

variable {φ : ∀ j, V (μ j) → Γ} {ψ : ∀ j, V n × Z j → ℂ}

/-! ## The lists, when all spaces `𝒵_g` are found -/

section
variable {m : ℕ} {φ : V m → Γ} {A A' K : Subgroup Γ}

omit [Group Γ] in
theorem length_bottom_le (o : List (V (m + 1))) : (bottom φ (perpBasis _ o)).length ≤ m := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1
    (List.filter_sublist (p := fun v => v 0 = 0) (l := perpBasis _ o))
  have ind := (isReducedList_perpBasis o).linearIndependent.comp f f.injective
  let c : V m →ₗ[ZMod 2] V (m + 1) := .pi (Fin.cases 0 .proj)
  have e : (perpBasis _ o).get ∘ f = c ∘ fun i => Fin.tail (((perpBasis _ o).filter fun v => v 0 = 0).get i) := by
    ext i k
    have := (List.mem_filter.1 (List.get_mem _ i)).2
    rw [Function.comp, ← hf]
    cases k using Fin.cases
    · simpa [c] using this
    · simp [c, Fin.tail]
  simpa [bottom, Fintype.card_fin] using (Fintype.card_fin _).ge.trans
    (LinearIndependent.of_comp c (e ▸ ind)).fintype_card_le_finrank

/-- The vectors `(0, z)` of the basis span the vectors `(0, z)` of the space. -/
private theorem mem_span_filter {o : List (V (m + 1))} {z : V (m + 1)}
    (hz : z ∈ Submodule.span (ZMod 2) {b | b ∈ perpBasis _ o}) (h0 : z 0 = 0) :
    z ∈ Submodule.span (ZMod 2) {b | b ∈ (perpBasis _ o).filter fun v => v 0 = 0} := by
  have ech := (isReducedList_perpBasis o).echelon.isRowEchelon
  generalize perpBasis _ o = B at *
  rcases B with _ | ⟨b, T⟩
  · simpa using hz
  have hT : ∀ v ∈ T, v 0 = 0 := fun v hv => by
    obtain ⟨i, rfl⟩ := List.get_of_mem hv
    exact ech (i₁ := 0) (i₂ := i.succ) (Fin.succ_pos _) (j₂ := 0) nofun
  have hT' : T.filter (fun v => v 0 = 0) = T := List.filter_eq_self.2 (by simpa using hT)
  obtain h | h := ZMod.two_cases (b 0)
  · simpa [List.filter_cons, h, hT'] using hz
  rw [show {v | v ∈ b :: T} = insert b {v | v ∈ T} by ext; simp, Submodule.mem_span_insert] at hz
  obtain ⟨a, t, ht, rfl⟩ := hz
  have t0 : t 0 = 0 := Submodule.span_le (p := LinearMap.ker (.proj 0 : V (m + 1) →ₗ[ZMod 2] _)) |>.2 hT ht
  obtain rfl : a = 0 := by simpa [h, t0] using h0
  simpa [List.filter_cons, h, hT'] using ht

/-- `B` is the basis of the space `𝒵_g` of Lemma 32.12. -/
private def Exact (φ : V m → Γ) (K : Subgroup Γ) (g : Γ) (B : List (V (m + 1))) : Prop :=
  (∃ o, B = perpBasis _ o) ∧ (∀ v, v ∈ Submodule.span (ZMod 2) {b | b ∈ B} ↔ liftMap φ g v ∈ K) ∧
    ∃ v ∈ Submodule.span (ZMod 2) {b | b ∈ B}, v 0 ≠ 0

/-- Proof of 32.15: as `𝒵_g` is not contained in `0 × 𝔽₂^μ`, its basis has a vector `(1, z)`, and `φ(z) g ∈ K`. -/
private theorem Exact.lifted {g : Γ} {B : List (V (m + 1))} (h : Exact φ K g B) :
    ∃ z, lifted φ g B = some (φ z * g) ∧ φ z * g ∈ K := by
  obtain ⟨-, mem, v, hv, h0⟩ := h
  cases e : B.find? fun v => v 0 = 1 with
  | none =>
    refine (h0 (Submodule.span_le (p := LinearMap.ker (.proj 0 : V (m + 1) →ₗ[ZMod 2] _))
      |>.2 (fun b hb => ?_) hv)).elim
    exact (ZMod.two_cases _).resolve_right (by simpa using List.find?_eq_none.1 e b hb)
  | some b =>
    have h1 : b 0 = 1 := by simpa using List.find?_some e
    refine ⟨_, by rw [Stab.lifted, e]; rfl, ?_⟩
    simpa [liftMap, h1, ZMod.val_one] using (mem b).1 (Submodule.subset_span (List.mem_of_find?_eq_some e))

/-- Proof of 32.15: the `φ(z)` for the vectors `(0, z)` lie in `K`, and with `A'` they generate `φ(𝒦) A' = K ∩ A`. -/
private theorem Exact.bottom (h : IsLayer A A' φ) (hK : A' ≤ K) {B : List (V (m + 1))} (hB : Exact φ K 1 B) :
    (∀ g ∈ bottom φ B, g ∈ K) ∧ K ⊓ A ≤ Subgroup.closure {g | g ∈ bottom φ B} ⊔ A' := by
  obtain ⟨⟨o, rfl⟩, mem, -⟩ := hB
  simp only [liftMap, one_pow, mul_one] at mem
  refine ⟨List.forall_mem_map.2 fun v hv => (mem v).1 (Submodule.subset_span (List.mem_filter.1 hv).1), ?_⟩
  rintro a ⟨haK : a ∈ K, ha : a ∈ A⟩
  obtain ⟨z, hz⟩ := h.onto a ha
  have hz' := mem_span_filter ((mem (Fin.cons 0 z)).2 (by simpa using mul_mem haK (inv_mem (hK hz)))) rfl
  suffices φ (Fin.tail (Fin.cons 0 z : V (m + 1))) ∈ Subgroup.closure {g | g ∈ Stab.bottom φ (perpBasis _ o)} ⊔ A' by
    simpa using mul_mem this (Subgroup.mem_sup_right hz)
  refine span_induction_add (p := fun v => φ (Fin.tail v) ∈ _) (fun v hv => ?_)
    (Subgroup.mem_sup_right h.covers.zero_mem) (fun v v' ih ih' => ?_) hz'
  · exact Subgroup.mem_sup_left (Subgroup.subset_closure (List.mem_map.2 ⟨v, hv, rfl⟩))
  · exact (h.mul_mem_iff le_sup_right (Fin.tail v) (Fin.tail v')).1 (mul_mem ih ih')

/-- The members of `L` lie in `K` and generate it modulo `A`. -/
private def Good (K A : Subgroup Γ) (L : List Γ) : Prop := (∀ g ∈ L, g ∈ K) ∧ K ≤ Subgroup.closure {g | g ∈ L} ⊔ A

/-- Proof of 32.15, the step of the induction, for `A = Γ_(i-1)`, `A' = Γ_i`, `K = H Γ_i`; `G` is the group `G_i`. -/
private theorem Good.next (h : IsLayer A A' φ) (hK : A' ≤ K) {L : List Γ} (hL : Good (K ⊔ A) A L)
    {B₁ : List (V (m + 1))} (h₁ : Exact φ K 1 B₁) {B : Fin L.length → List (V (m + 1))}
    (hB : ∀ l, Exact φ K L[l] (B l)) :
    Good K A' ((List.ofFn fun l : Fin L.length => lifted φ L[l] (B l)).reduceOption ++ bottom φ B₁) := by
  choose z lifted_eq lifted_mem using fun l => (hB l).lifted
  obtain ⟨bottom_mem, bottom_generates⟩ := h₁.bottom h hK
  simp only [lifted_eq]
  set L' := (List.ofFn fun l : Fin L.length => some (φ (z l) * L[l])).reduceOption ++ bottom φ B₁
  have mem g : g ∈ L' ↔ (∃ l, φ (z l) * L[l] = g) ∨ g ∈ bottom φ B₁ := by simp [L', List.reduceOption_mem_iff]
  let G := Subgroup.closure {g | g ∈ L'} ⊔ A'
  have inside : ∀ g ∈ L', g ∈ K := fun g hg => ((mem g).1 hg).elim (fun ⟨l, e⟩ => e ▸ lifted_mem l) (bottom_mem g)
  have le_K : G ≤ K := sup_le ((Subgroup.closure_le _).2 inside) hK
  have congruent (l : Fin L.length) : L[l] ∈ G ⊔ A := by
    have member : φ (z l) * L[l] ∈ G := Subgroup.mem_sup_left (Subgroup.subset_closure ((mem _).2 (.inl ⟨l, rfl⟩)))
    simpa using mul_mem (inv_mem (Subgroup.mem_sup_right (h.mem (z l)))) (Subgroup.mem_sup_left member : _ ∈ G ⊔ A)
  have contains : K ⊓ A ≤ G :=
    bottom_generates.trans (sup_le_sup_right (Subgroup.closure_mono fun g hg => (mem g).2 (.inr hg)) _)
  have covers : K ≤ G ⊔ A :=
    calc K ≤ Subgroup.closure {g | g ∈ L} ⊔ A := le_sup_left.trans hL.2
      _ ≤ G ⊔ A := sup_le ((Subgroup.closure_le _).2 fun g hg => (List.get_of_mem hg).elim fun l e => e ▸ congruent l)
          le_sup_right
  refine ⟨inside, fun g hg => ?_⟩
  have := h.normal
  obtain ⟨g', mem_G, γ, mem_A, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (covers hg)
  have mem_K : γ ∈ K := (Subgroup.mul_mem_cancel_left _ (le_K mem_G)).1 hg
  exact mul_mem mem_G (contains ⟨mem_K, mem_A⟩)

variable {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z] {ψ : V n × Z → ℂ} {c M : ℕ}

theorem length_le_of_mem_round {L L' : List Γ} (h : L' ∈ (round e c ψ φ L).support) : L'.length ≤ L.length + m := by
  simp only [round, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, basisLaw,
    PMF.mem_support_map_iff] at h
  obtain ⟨_, ⟨o, -, rfl⟩, B, -, rfl⟩ := h
  rw [List.length_append]
  exact Nat.add_le_add ((List.reduceOption_length_le _).trans List.length_ofFn.le) (length_bottom_le _)

/-- Proof of 32.15: by Lemma 4.8, `𝒵'_g = 𝒵_g` except with probability `1/M`, after the replacement. -/
private theorem pr_exact (h : IsLayer A A' φ) (hK : A' ≤ K) (hψ : Hides ((regular e).beside Z) K ψ) {D : ℕ} (hD : m ≤ D)
    (hM : 2 ≤ M) {g : Γ} (hg : g ∈ K ⊔ A) :
    1 - (M : ℝ)⁻¹ ≤ (basisLaw e (D + Nat.clog 2 M) ψ φ g).prob {B | Exact φ K g B} := by
  obtain ⟨𝒵, dim, ne, hF, mem⟩ := h.exists_liftSpace hK hg
  have codim := 𝒵.finrank_quotient_add_finrank
  rw [Module.finrank_fin_fun] at codim
  rw [basisLaw, PMF.pr_map]
  refine (simon_clog hψ hF (by omega) hM).trans (PMF.pr_mono _ fun o ho => ?_)
  have : Submodule.span (ZMod 2) {b | b ∈ perpBasis _ (List.ofFn o)} = 𝒵 :=
    (Submodule.ext fun _ => by simp [span_perpBasis, Submodule.mem_perp_span, mem_orth]).trans ho
  exact ⟨⟨_, rfl⟩, this ▸ mem, this ▸ ne⟩

/-- The same for `g = 1` and all members of the list. -/
private theorem pr_round (h : IsLayer A A' φ) (hK : A' ≤ K) (hψ : Hides ((regular e).beside Z) K ψ) {D : ℕ} (hD : m ≤ D)
    (hM : 2 ≤ M) {L : List Γ} (hL : Good (K ⊔ A) A L) : 1 - (1 + L.length) * (M : ℝ)⁻¹ ≤
      (round e (D + Nat.clog 2 M) ψ φ L).prob {L' | Good K A' L'} := by
  refine le_trans ?_ (PMF.le_pr_bind _ _ (S := {B | Exact φ K 1 B})
    (δ := ∑ _ : Fin L.length, (M : ℝ)⁻¹) (Finset.sum_nonneg fun _ _ => by positivity) fun B₁ h₁ => ?_)
  · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    linarith [pr_exact e h hK hψ hD hM (one_mem _)]
  refine (PMF.le_pr_pi_forall _ fun l => pr_exact e h hK hψ hD hM (hL.1 _ (List.getElem_mem l.2))).trans
    (le_of_le_of_eq (PMF.pr_mono _ fun B hB => ?_) (PMF.pr_map _ _ _).symm)
  exact hL.next h hK h₁ hB

/-! ## The preparation circuits are applied first -/

/-- The list is extended to the length `M`; the results for the further entries are not read. -/
private theorem first_round {Φ : V n × Z → ℂ} {δ : ℝ} (h : nsq ψ = 1 ∧ nsq Φ = 1 ∧ knorm (ψ - Φ) ≤ δ) {P : Type}
    {L : P → List Γ} (hL : ∀ p, (L p).length ≤ M) :
    PreparedFirst (c * ((1 + M) * δ)) (fun p => round e c ψ φ (L p)) fun p => round e c Φ φ (L p) := by
  have one {A : Type} (g : A → Γ) :
      PreparedFirst (c * δ) (fun a => basisLaw e c ψ φ (g a)) fun a => basisLaw e c Φ φ (g a) :=
    (first_fourierLaw h.1 h.2.1 h.2.2 _ (fun a => liftMap φ (g a)) c).map id _
  have others := (PreparedFirst.pi
    (law := fun (p : P × List (V (m + 1))) (l : Fin M) => basisLaw e c ψ φ ((L p.1).getD l 1))
    (law' := fun p l => basisLaw e c Φ φ ((L p.1).getD l 1)) (one _)).map id fun p B =>
      (List.ofFn fun l => lifted φ (L p.1)[l] (B (l.castLE (hL p.1)))).reduceOption ++ bottom φ p.2
  have padded (ψ : V n × Z → ℂ) p : round e c ψ φ (L p) = (basisLaw e c ψ φ 1).bind fun B₁ =>
      (PMF.pi fun l : Fin M => basisLaw e c ψ φ ((L p).getD l 1)).map fun B =>
        (List.ofFn fun l => lifted φ (L p)[l] (B (l.castLE (hL p)))).reduceOption ++ bottom φ B₁ := by
    have dropped : (PMF.pi fun l : Fin (L p).length => basisLaw e c ψ φ (L p)[l]) =
        (PMF.pi fun l : Fin M => basisLaw e c ψ φ ((L p).getD l 1)).map fun B l => B (l.castLE (hL p)) := by
      simp [PMF.map_pi_injective _ (Fin.castLE_injective _)]
    rw [round, dropped]
    exact congrArg _ (funext fun _ => PMF.map_comp ..)
  simp only [padded]
  exact ((one fun _ => 1).bind others).mono (le_of_eq (by rw [Fintype.card_fin]; ring))

end

/-- `𝓛_i` has at most `μ_(<i+1)` members. Hence `𝒰_(i+1)` is applied at most `μ̄ (1 + μ_(<i+1))` times. -/
theorem length_le_of_mem_lists {c i : ℕ} {L : List Γ} (h : L ∈ (lists e c φ ψ i).support) : L.length ≤ muBelow μ i := by
  induction i generalizing L with
  | zero => simpa [lists, muBelow] using h
  | succ i ih =>
    obtain ⟨L', h', h⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact (length_le_of_mem_round e h).trans
      (by rw [muBelow, Finset.sum_range_succ]; exact Nat.add_le_add_right (ih h') _)

section
variable {Φ : ∀ j, V n × Z j → ℂ} {δ : ℕ → ℝ} {c : ℕ}

/-- As the `𝒰_i` act on fresh qubits and do not depend on outcomes, they may be applied first. -/
private theorem first_lists : ∀ {i}, (∀ j < i, nsq (ψ j) = 1 ∧ nsq (Φ j) = 1 ∧ knorm (ψ j - Φ j) ≤ δ j) →
    PreparedFirst (c * ∑ j ∈ Finset.range i, (1 + muBelow μ j) * δ j) (fun _ : Unit => lists e c φ ψ i)
      fun _ => lists e c φ Φ i
  | 0, _ => (PreparedFirst.pure fun _ => []).mono (by simp)
  | i + 1, h => by
    have short (ψ : ∀ j, V n × Z j → ℂ) : lists e c φ ψ (i + 1) = (lists e c φ ψ i).bind fun L =>
        round e c (ψ i) (φ i) (if L.length ≤ muBelow μ i then L else []) :=
      PMF.bind_congr_support fun L hL => by rw [ite_eq_left (length_le_of_mem_lists e hL)]
    simp only [short, Finset.sum_range_succ, mul_add (c : ℝ)]
    exact (first_lists fun j hj => h j (by omega)).bind
      (first_round e (h i i.lt_succ_self) fun _ => by split <;> simp [*])

/-- Proof of 32.15: the distribution of the output changes by at most `μ̄ ∑ (1 + μ_(<i)) δ_i` if the results of the
preparation circuits are replaced. -/
theorem tv_lists_le (h : ∀ j < ℓ, nsq (ψ j) = 1 ∧ nsq (Φ j) = 1 ∧ knorm (ψ j - Φ j) ≤ δ j) :
    (lists e c φ ψ ℓ).totalVariation (lists e c φ Φ ℓ) ≤ c * ∑ j ∈ Finset.range ℓ, (1 + muBelow μ j) * δ j :=
  (first_lists e h).tv_le ()

end

/-- Proof of 32.15: the induction on `i`, after the replacement. -/
private theorem pr_lists {S : ℕ → Subgroup Γ} (hS : IsSeries ℓ μ S φ) {H : Subgroup Γ}
    (hψ : ∀ j < ℓ, Hides ((regular e).beside (Z j)) (H ⊔ S (j + 1)) (ψ j)) {D M : ℕ} (hD : ∀ j < ℓ, μ j ≤ D)
    (hM : 2 ≤ M) : ∀ i ≤ ℓ, 1 - ∑ j ∈ Finset.range i, (1 + muBelow μ j) * (M : ℝ)⁻¹ ≤
      (lists e (D + Nat.clog 2 M) φ ψ i).prob {L | Good (H ⊔ S i) (S i) L}
  | 0, _ => by
    refine le_trans ?_ (PMF.pr_mono _ (A := {[]}) (by simp [Good, hS.top]))
    simp [lists, PMF.real]
  | i + 1, hi => by
    have lay := hS.layer i hi
    refine le_trans ?_ (PMF.le_pr_bind _ _ (S := {L | Good (H ⊔ S i) (S i) L ∧ L.length ≤ muBelow μ i})
      (δ := (1 + muBelow μ i) * (M : ℝ)⁻¹) (by positivity) fun L hL => ?_)
    · rw [Finset.sum_range_succ]
      refine (sub_add_eq_sub_sub ..).trans_le (sub_le_sub_right ((pr_lists hS hψ hD hM i (by omega)).trans ?_) _)
      exact PMF.pr_le_of_support fun L hL good => ⟨good, length_le_of_mem_lists e hL⟩
    exact le_trans (by gcongr; exact hL.2) (pr_round e lay le_sup_right (hψ i hi) (hD i hi) hM
      (by rw [sup_assoc, sup_eq_right.2 lay.le]; exact hL.1))

theorem muBelow_mono {i j : ℕ} (h : i ≤ j) : muBelow μ i ≤ muBelow μ j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem le_muBelow {i j : ℕ} (h : j < i) : μ j ≤ muBelow μ i :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 h)

theorem muBar_pos (hℓ : 1 ≤ ℓ) : 0 < muBar ℓ μ := Nat.add_pos_right _ (Nat.clog_pos one_lt_two (by nlinarith))

theorem sum_lists_le {a b : ℕ} {h : ℕ → ℕ} (le : ∀ j < ℓ, h j ≤ b) :
    ∑ j ∈ Finset.range ℓ, a * (1 + muBelow μ j) * h j ≤ a * ℓ * (1 + muBelow μ ℓ) * b := by
  refine (Finset.sum_le_card_nsmul _ _ (a * (1 + muBelow μ ℓ) * b) fun j hj => ?_).trans_eq
    (by rw [Finset.card_range, smul_eq_mul]; ring)
  gcongr
  exacts [muBelow_mono (Finset.mem_range.1 hj).le, le j (Finset.mem_range.1 hj)]

/-- Proof of 32.15: at most `ℓ (1 + μ_Σ)` choices of `i` and `g`, and the choice of `μ̄`. -/
private theorem union_le (hℓ : 1 ≤ ℓ) :
    ∑ j ∈ Finset.range ℓ, (1 + muBelow μ j) * ((16 * ℓ * (1 + muBelow μ ℓ) : ℕ) : ℝ)⁻¹ ≤ 1 / 16 := by
  have sum : ∑ j ∈ Finset.range ℓ, (1 + muBelow μ j : ℝ) ≤ ℓ * (1 + muBelow μ ℓ) := by
    simpa using (Nat.cast_le (α := ℝ)).2 (sum_lists_le (μ := μ) (a := 1) (h := fun _ => 1) fun _ _ => le_rfl)
  rw [← Finset.sum_mul, mul_inv_le_iff₀ (by positivity)]
  push_cast
  linarith

/-- The output in Proposition 32.15; the whole statement is `Stab.FindCircuit`. -/
theorem pr_find {S : ℕ → Subgroup Γ} (hS : IsSeries ℓ μ S φ) {H : Subgroup Γ} {δ : ℕ → ℝ}
    (hψ : ∀ j < ℓ, Prepares e (H ⊔ S (j + 1)) (δ j) (ψ j)) :
    (∀ L ∈ (find e ℓ φ ψ).support, L.length ≤ muBelow μ ℓ) ∧
    1 - 1 / 16 - muBar ℓ μ * ∑ j ∈ Finset.range ℓ, (1 + muBelow μ j) * δ j ≤
      (find e ℓ φ ψ).prob {L | (∀ g ∈ L, g ∈ H) ∧ Subgroup.closure {g | g ∈ L} = H} := by
  choose! Φ hΦ near using fun j hj => (hψ j hj).near
  have replace := (PMF.abs_pr_sub_le_tv _ _ {L | (∀ g ∈ L, g ∈ H) ∧ Subgroup.closure {g | g ∈ L} = H}).trans
    (tv_lists_le e (φ := φ) (c := muBar ℓ μ) fun j hj => ⟨(hψ j hj).unit, (hΦ j hj).nsq_eq, near j hj⟩)
  have exact := (pr_lists e hS hΦ (D := (Finset.range ℓ).sup μ) (M := 16 * ℓ * (1 + muBelow μ ℓ))
    (fun j hj => Finset.le_sup (Finset.mem_range.2 hj)) (by nlinarith [hS.pos]) ℓ le_rfl).trans
    (PMF.pr_mono _ (B := {L | (∀ g ∈ L, g ∈ H) ∧ Subgroup.closure {g | g ∈ L} = H}) fun L ⟨h₁, h₂⟩ => by
      rw [hS.bot, sup_bot_eq] at h₁ h₂
      exact ⟨h₁, le_antisymm ((Subgroup.closure_le _).2 h₁) (by simpa using h₂)⟩)
  refine ⟨fun _ => length_le_of_mem_lists e, ?_⟩
  rw [← muBar] at exact
  rw [find]
  linarith [union_le (μ := μ) hS.pos, (abs_le.1 replace).1]

end QL.Stab
