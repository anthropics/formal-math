/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Index.List
public import QL.Tree.Size.Matrix

/-! # Polynomial time: index types and functions -/

public section

namespace QL

variable {Γ : Ctx} {J K : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enumeration (K i)]
  [∀ i, Enc (K i)] {α β γ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)] {n : Γ.ι → ℕ}

/-! ## Index types -/

namespace PolyEnum

theorem const {ι : Type} [Enumeration ι] [Enc ι] : PolyEnum Γ fun _ => ι := Poly.const _

@[poly] theorem fin (hn : PolyU Γ n) : PolyEnum Γ fun i => Fin (n i) :=
  hn.list_finRange.resize_small ((Small.fin hn.bd).list hn.bd) fun _ => by simp

@[poly] theorem prod (hJ : PolyEnum Γ J) (hK : PolyEnum Γ K) : PolyEnum Γ fun i => J i × K i := hJ.list_product hK

@[poly] theorem sum (hJ : PolyEnum Γ J) (hK : PolyEnum Γ K) : PolyEnum Γ fun i => J i ⊕ K i :=
  (hJ.list_map (.inl .var)).list_append (hK.list_map (.inr .var))

@[poly]
theorem option (hJ : PolyEnum Γ J) : PolyEnum Γ fun i => Option (J i) := Poly.none.cons (hJ.list_map (.some .var))

@[poly] theorem subtype {P : ∀ i, J i → Prop} (hJ : PolyEnum Γ J) (hP : Poly (Γ.all J) fun p => P p.1 p.2.1) :
    PolyEnum Γ fun i => {j // P i j} := by
  classical
  exact (hJ.list_filter (q := fun i j => decide (P i j)) hP.ofAll.decide).of_enc fun i => (enc_enum_subtype _).symm

@[poly] theorem sigma {L : ∀ i, J i → Type} [∀ i j, Enumeration (L i j)] [∀ i j, Enc (L i j)] (hJ : PolyEnum Γ J)
    (hL : PolyEnum (Γ.all J) fun p => L p.1 p.2.1) : PolyEnum Γ fun i => Σ j, L i j := hJ.list_sigma hL.ofAll

theorem small (hJ : PolyEnum Γ J) : Small Γ J fun _ _ => True := (Small.mem hJ).mono fun _ _ _ => Enumeration.complete _

/-- The first list of indices, with the better of the two bounds for its size. -/
theorem better (h h' : PolyEnum Γ J) : PolyEnum Γ J := h.resize (h.leafCount.better h'.leafCount)

@[poly] theorem enumCard (hJ : PolyEnum Γ J) : PolyU Γ fun i => Enumeration.card (J i) := hJ.un_length

/-- The number of indices is read off the number, not off the list of the indices. -/
@[poly 1100] theorem _root_.QL.PolyU.enumCard_fin {Γ : Ctx} {n : Γ.ι → ℕ} (h : PolyU Γ n) :
    PolyU Γ fun i => Enumeration.card (Fin (n i)) :=
  h.congr fun _ => congrArg UnaryNumber.mk (Enumeration.card_fin _).symm

@[poly_fwd] theorem un (h : PolyEnum Γ fun i => Fin (n i)) : PolyU Γ n :=
  h.enumCard.congr fun _ => congrArg UnaryNumber.mk (Enumeration.card_fin _)

@[poly] theorem card [∀ i, Fintype (J i)] (hJ : PolyEnum Γ J) : PolyU Γ fun i => Fintype.card (J i) :=
  hJ.enumCard.congr fun _ => congrArg UnaryNumber.mk (Enumeration.card_eq _)

theorem card_bd [∀ i, Fintype (J i)] (hJ : PolyEnum Γ J) : PBd Γ fun i => Fintype.card (J i) := hJ.card.bd

end PolyEnum

@[poly 1100] theorem PBd.card_fin (hn : PolyU Γ n) : PBd Γ fun i => Fintype.card (Fin (n i)) :=
  hn.bd.of_le fun _ => (Fintype.card_fin _).le

namespace Poly

/-! ## Functions -/

section
variable {δ : ∀ i, J i → Type} [∀ i j, Enc (δ i j)] {f : ∀ i j, δ i j} {j : ∀ i, J i}

@[poly_role lam]
theorem lam (hJ : PolyEnum Γ J) (hf : Poly (Γ.all J) fun p => f p.1 p.2.1) : Poly Γ f :=
  hJ.list_map (f := fun i j => (⟨j, f i j⟩ : Σ j, δ i j)) (var.mk hf).ofAll

theorem graph (hf : Poly Γ f) :
    Poly Γ fun i => (Enumeration.list : List (J i)).map fun j => (⟨j, f i j⟩ : Σ j, δ i j) := hf

@[poly_fwd] theorem enum_of_fun (hf : Poly Γ f) : PolyEnum Γ J :=
  resize ((hf.graph.list_map (f := fun _ p => p.1) var.sigma_fst).congr fun _ => by simp [Function.comp_def])
    (hf.leafCount.of_le fun _ => leafCount_enum_le _)

/-- The pair `⟨j i, f i (j i)⟩` is looked up in the graph. -/
@[poly_role app]
theorem app [∀ i, Enc.Injective (J i)] (hf : Poly Γ f) (hj : Poly Γ j) : Poly Γ fun i => f i (j i) := by
  classical
  let entry i (k : J i) := ((Enumeration.list : List (J i)).map fun j => (⟨j, f i j⟩ : Σ j, δ i j)).find? (·.1 = k)
  have found i k : entry i k = .some ⟨k, f i k⟩ := by
    obtain ⟨k', hk'⟩ :=
      Option.isSome_iff_exists.1 (List.find?_isSome (p := (· = k)).2 ⟨k, Enumeration.complete _, by simp⟩)
    obtain rfl : k' = k := by simpa using List.find?_some hk'
    simp only [entry, List.find?_map, Function.comp_def, hk', Option.map_some]
  have look_up : Poly Γ fun i => Option.some (⟨j i, f i (j i)⟩ : Σ j, δ i j) :=
    (hj.let_ (f := entry) (hf.graph.weaken.list_find? (by poly))).congr fun i => found i _
  exact look_up.tl.tl

/-- The entry for `j i` in the graph is replaced; entries are read as pairs of trees. -/
@[poly]
theorem update [∀ i, DecidableEq (J i)] [∀ i, Enc.Injective (J i)] {a : ∀ i, δ i (j i)} (hf : Poly Γ f) (hj : Poly Γ j)
    (ha : Poly Γ a) : Poly Γ fun i => Function.update (f i) (j i) (a i) := by
  let replace i (x : BinaryTree × BinaryTree) :=
    ((Enumeration.list : List (J i)).map fun j => (⟨j, f i j⟩ : Σ j, δ i j)).map
    fun p => if QL.enc p.1 = x.1 then x else (QL.enc p.1, QL.enc p.2)
  have replaced : Poly Γ fun i => replace i (QL.enc (j i), QL.enc (a i)) :=
    (hj.enc.mk ha.enc).let_ (hf.graph.weaken.list_map (by poly))
  refine (replaced.of_enc fun i => ?_).resize ((hf.leafCount.add ha.leafCount).of_le fun _ => leafCount_update_le ..)
  unfold replace
  rw [List.map_map]
  refine enc_map_congr fun k _ => ?_
  obtain rfl | ne := eq_or_ne k (j i)
  · simp
    rfl
  · simp [ne, enc_inj]
    rfl

end

/-- The newest object is a function; its value at an older object. -/
theorem var_app [∀ i, Enc.Injective (K i)] {P : ∀ i, (K i → α i) → Prop} {k : ∀ i, K i} (hk : Poly Γ k) :
    Poly (Γ.ext (fun i => K i → α i) P) fun p => p.2.1 (k p.1) :=
  app (Γ := Γ.ext _ P) (f := fun p => p.2.1) var hk.weaken

@[poly] theorem enumEquiv {k : ∀ i, Fin (Enumeration.card (J i))} (hJ : PolyEnum Γ J) (hk : Poly Γ k) :
    Poly Γ fun i => Enumeration.equiv (J i) (k i) := by
  refine (hJ.list_getElem?_un (hk.un_fin_val hJ.enumCard.bd)).tl.congr fun i => ?_
  simp only [List.getElem?_eq_getElem (l := Enumeration.list) (k i).2]
  rfl

@[poly] theorem enumEquiv_symm [∀ i, Enc.Injective (J i)] {j : ∀ i, J i} (hJ : PolyEnum Γ J) (hj : Poly Γ j) :
    Poly Γ fun i => (Enumeration.equiv (J i)).symm (j i) := by
  classical exact (hj.un_idxOf hJ).toPoly

@[poly_role forallEnum]
theorem forall_enum {P : ∀ i, J i → Prop} (hJ : PolyEnum Γ J) (hP : Poly (Γ.all J) fun p => P p.1 p.2.1) :
    Poly Γ fun i => ∀ j, P i j :=
  (hJ.list_forall hP.ofAll).congr fun _ => by simp

@[poly]
theorem exists_enum {P : ∀ i, J i → Prop} (hJ : PolyEnum Γ J) (hP : Poly (Γ.all J) fun p => P p.1 p.2.1) :
    Poly Γ fun i => ∃ j, P i j :=
  (hJ.list_exists hP.ofAll).congr fun _ => by simp

section
variable {f g : ∀ i, J i → α i} {a : ∀ i, α i} {j : ∀ i, J i}

theorem pairs : (Poly Γ fun i => (Enumeration.list : List (J i)).map fun j => (j, f i j)) ↔ Poly Γ f :=
  ⟨(·.of_enc fun _ => enc_map_congr fun _ _ => rfl), (·.of_enc fun _ => enc_map_congr fun _ _ => rfl)⟩

/-- The values, in the order of the indices. -/
@[poly] theorem values (hf : Poly Γ f) : Poly Γ fun i => (Enumeration.list : List (J i)).map (f i) :=
  resize (((pairs.2 hf).list_map (f := fun _ p => p.2) var.snd).congr fun _ => List.map_map)
    (hf.leafCount.of_le fun _ => leafCount_values_le _)

theorem restrict {P : ∀ i, J i → Prop} [∀ i, Enc.Injective (J i)] (hf : Poly Γ f)
    (hP : PolyEnum Γ fun i => {j // P i j}) :
    Poly Γ fun i (j : {j // P i j}) => f i j := by
  exact (lam hP (by poly)).resize (hf.leafCount.of_le fun i => leafCount_restrict_le (P i) (f i))

@[poly] theorem ofFn_fun {f : ∀ i, Fin (n i) → α i} (hf : Poly Γ f) : Poly Γ fun i => List.ofFn (f i) :=
  hf.values.congr fun _ => List.ofFn_eq_map.symm

/-- The dimension in unary, from a vector. -/
theorem un_dim {f : ∀ i, Fin (n i) → α i} (hf : Poly Γ f) : PolyU Γ n := hf.enum_of_fun.un

@[poly] theorem fun_const (hJ : PolyEnum Γ J) (ha : Poly Γ a) : Poly Γ fun i => Function.const (J i) (a i) :=
  ha.let_ (f := fun i => Function.const (J i)) (lam hJ.weaken var.weaken)

/-- A map of the values. -/
@[poly] theorem fun_map {φ : ∀ i, α i → β i} (hf : Poly Γ f) (hφ : Poly (Γ.all α) fun p => φ p.1 p.2.1) :
    Poly Γ fun i => φ i ∘ f i :=
  pairs.1 <| ((pairs.2 hf).list_map (f := fun i p => (p.1, φ i p.2)) (by poly)).congr fun _ => List.map_map

theorem comp_rev {l : Γ.ι → ℕ} {f : ∀ i, Fin (l i) → α i} (hl : PolyU Γ l) (hf : Poly Γ f) :
    Poly Γ fun i => f i ∘ Fin.rev := by
  refine pairs.1 (((PolyEnum.fin hl).list_zip hf.values.list_reverse).congr fun _ => ?_)
  refine List.ext_getElem (by simp [Enumeration.list]) fun _ _ _ => ?_
  simp [Enumeration.list, Fin.rev, Nat.sub_sub, add_comm]

theorem fun_map₂ {g : ∀ i, J i → β i} {φ : ∀ i, α i → β i → γ i} (hf : Poly Γ f) (hg : Poly Γ g)
    (hφ : Poly (Γ.all fun i => α i × β i) fun p => φ p.1 p.2.1.1 p.2.1.2) :
    Poly Γ fun i j => φ i (f i j) (g i j) :=
  pairs.1 <| ((pairs.2 hf).list_zipWith (f := fun i p y => (p.1, φ i p.2 y)) hg.values (by poly)).congr
    fun _ => by simp [List.zipWith_map, List.zipWith_self]

@[poly] theorem pi_zero [∀ i, Zero (α i)] (hJ : PolyEnum Γ J) (h : Poly Γ fun i => (0 : α i)) :
    Poly Γ fun i => (0 : J i → α i) := fun_const hJ h

@[poly] theorem pi_one [∀ i, One (α i)] (hJ : PolyEnum Γ J) (h : Poly Γ fun i => (1 : α i)) :
    Poly Γ fun i => (1 : J i → α i) := fun_const hJ h

@[poly] theorem pi_add [∀ i, Add (α i)] (hf : Poly Γ f) (hg : Poly Γ g)
    (h : Poly (Γ.all fun i => α i × α i) fun p => p.2.1.1 + p.2.1.2) : Poly Γ fun i => f i + g i :=
  fun_map₂ (φ := fun _ => (· + ·)) hf hg h

@[poly] theorem pi_sub [∀ i, Sub (α i)] (hf : Poly Γ f) (hg : Poly Γ g)
    (h : Poly (Γ.all fun i => α i × α i) fun p => p.2.1.1 - p.2.1.2) : Poly Γ fun i => f i - g i :=
  fun_map₂ (φ := fun _ => (· - ·)) hf hg h

@[poly] theorem pi_mul [∀ i, Mul (α i)] (hf : Poly Γ f) (hg : Poly Γ g)
    (h : Poly (Γ.all fun i => α i × α i) fun p => p.2.1.1 * p.2.1.2) : Poly Γ fun i => f i * g i :=
  fun_map₂ (φ := fun _ => (· * ·)) hf hg h

@[poly] theorem pi_neg [∀ i, Neg (α i)] (hf : Poly Γ f) (h : Poly (Γ.all α) fun p => -p.2.1) : Poly Γ fun i => -f i :=
  fun_map (φ := fun _ => (-·)) hf h

@[poly] theorem pi_smul {S : Γ.ι → Type} [∀ i, SMul (S i) (α i)] {c : ∀ i, S i} (hf : Poly Γ f)
    (h : Poly (Γ.all α) fun p => c p.1 • p.2.1) : Poly Γ fun i => c i • f i := fun_map (φ := fun i => (c i • ·)) hf h

@[poly] theorem pi_single [∀ i, DecidableEq (J i)] [∀ i, Enc.Injective (J i)] [∀ i, Zero (α i)] (hJ : PolyEnum Γ J)
    (hj : Poly Γ j) (ha : Poly Γ a) (h : Poly Γ fun i => (0 : α i)) :
    Poly Γ fun i => (Pi.single (j i) (a i) : J i → α i) :=
  ((hj.mk (ha.mk h)).let_ (f := fun _ x k => if k = x.1 then x.2.1 else x.2.2) (by poly)).congr
    fun _ => funext fun _ => (Pi.single_apply ..).symm

@[poly] theorem fun_sum_elim {g : ∀ i, K i → α i} (hf : Poly Γ f) (hg : Poly Γ g) :
    Poly Γ fun i => Sum.elim (f i) (g i) := by
  have left := (pairs.2 hf).list_map (f := fun i p => ((.inl p.1 : J i ⊕ K i), p.2)) (by poly)
  have right := (pairs.2 hg).list_map (f := fun i p => ((.inr p.1 : J i ⊕ K i), p.2)) (by poly)
  refine pairs.1 ((left.list_append right).congr fun i => ?_)
  change _ = List.map _ (_ ++ _)
  simp [Function.comp_def]

@[poly] theorem injective [∀ i, Enc.Injective (α i)] (hf : Poly Γ f) : Poly Γ fun i => Function.Injective (f i) :=
  hf.values.list_nodup.congr fun _ => by simp [List.nodup_map_iff_inj_on Enumeration.nodup, Function.Injective]

end

end Poly

/-! ## Small functions and matrices -/

theorem Small.dpi {δ : ∀ i, J i → Type} [∀ i j, Enc (δ i j)] {P : ∀ i, (Σ j, δ i j) → Prop} (hJ : PolyEnum Γ J)
    (h : Small Γ (fun i => Σ j, δ i j) P) : Small Γ (fun i => ∀ j, δ i j) fun i f => ∀ j, P i ⟨j, f j⟩ :=
  (h.list hJ.enumCard.bd).of_leafCount_le fun _ f hf =>
    ⟨Enumeration.list.map fun j => ⟨j, f j⟩, ⟨(List.length_map _).le, by simpa using hf⟩, le_rfl⟩

/-- Functions with small values are small. -/
theorem Small.lam {δ : ∀ i, J i → Type} [∀ i j, Enc (δ i j)] {P : ∀ i j, δ i j → Prop} (hJ : PolyEnum Γ J)
    (h : Small (Γ.all J) (fun p => δ p.1 p.2.1) fun p => P p.1 p.2.1) :
    Small Γ (fun i => ∀ j, δ i j) fun i f => ∀ j, P i j (f j) := by
  obtain ⟨_, at_index, value_le⟩ := h
  obtain ⟨m, hm, uniform⟩ := at_index.of_ext hJ.small
  refine .of_le (hJ.leafCount.add (hJ.enumCard.bd.mul hm)) fun i f hf => leafCount_fun_le f fun j => ?_
  exact (value_le ⟨i, j, trivial⟩ _ (hf j)).trans (uniform ..)

theorem Small.pi {P : ∀ i, α i → Prop} (hJ : PolyEnum Γ J) (h : Small Γ α P)
    (count : Known hJ.enumCard.bd := by poly) : Small Γ (fun i => J i → α i) fun i f => ∀ j, P i (f j) :=
  have ⟨_, hm, le⟩ := h
  .of_le (hJ.leafCount.add (PBd.mul count hm)) fun i f hf => leafCount_fun_le f fun j => le i _ (hf j)

/-- `Small.pi` without the list of the indices. -/
theorem Small.finPi {P : ∀ i, α i → Prop} (hn : PBd Γ n) (h : Small Γ α P) :
    Small Γ (fun i => Fin (n i) → α i) fun i f => ∀ j, P i (f j) := by
  obtain ⟨m, hm, le⟩ := h
  have bound : PBd Γ fun i => n i * (2 * (n i).size + 1 + m i) + 1 := by poly [hn.lg]
  exact .of_le bound fun i f hf => leafCount_fin_fun_le (fun j => le i _ (hf j)) (n i).lt_size_self.le

theorem Small.matrix {P : ∀ i, α i → Prop} (hJ : PolyEnum Γ J) (hK : PolyEnum Γ K) (h : Small Γ α P)
    (cells : Known (hJ.enumCard.bd.mul hK.enumCard.bd) := by poly) (rows : Known hJ.enumCard.bd := by poly) :
    Small Γ (fun i => Matrix (J i) (K i) (α i)) fun i A => ∀ j k, P i (A j k) :=
  have ⟨_, hm, le⟩ := h
  .of_le (hJ.leafCount.add ((PBd.mul rows hK.leafCount).add (PBd.mul cells hm))) fun i _ hA =>
    leafCount_matrix_le_of_le fun j k => le i _ (hA j k)

/-- The size of a matrix bounds the number of its entries. -/
theorem PBd.cells {A : ∀ i, Matrix (J i) (K i) (α i)} (hA : Poly Γ A) :
    PBd Γ fun i => Enumeration.card (J i) * Enumeration.card (K i) := hA.leafCount.of_le fun _ => card_mul_card_le _

/-- Matrices with small entries, of the shape of a given matrix. -/
theorem Small.like {A : ∀ i, Matrix (J i) (K i) (α i)} {P : ∀ i, β i → Prop} (hA : Poly Γ A) (h : Small Γ β P)
    (cells : Known (PBd.cells hA) := by poly) :
    Small Γ (fun i => Matrix (J i) (K i) (β i)) fun i B => ∀ j k, P i (B j k) := by
  obtain ⟨_, hm, le⟩ := h
  exact .of_le (hA.leafCount.add (PBd.mul cells hm)) fun i _ hB => leafCount_le_of_shape _ fun j k => le i _ (hB j k)

/-- The size of a matrix from the shape of another one and a bound for the entries. -/
theorem Poly.resize_shape {A : ∀ i, Matrix (J i) (K i) (α i)} {B : ∀ i, Matrix (J i) (K i) (β i)}
    {S : ∀ i, β i → Prop} (hB : Poly Γ B) (hA : Poly Γ A) (hS : Small Γ β S) (h : ∀ i j k, S i (B i j k))
    (cells : Known (PBd.cells hA) := by poly) : Poly Γ B :=
  hB.resize_small (.like hA hS cells) h

end QL
