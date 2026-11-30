/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Lemmas.Trusted.Machine.Sizes

/-! # Programs that compute the room for the outputs of the algorithms with a rank-two oracle

A guest of the machine returns as many words as are fixed when it is called. These numbers do not depend on `c_s`. -/

public section

namespace QL.Part3

open Alg Approx ModuleLattices _root_.QL.RankTwo

/-- Given `x`, the program `R` computes a short number `w` such that `good` outputs fit into `w` words; `b` bounds `w`
and the time. -/
@[expose] def Rooms {α β : Type} [Enc α] [Enc β] (R : Crypto.Prog Empty Empty) (e : ℕ) (x : α) (good : β → Prop)
    (b : ℕ) : Prop :=
  ∃ w t : ℕ, ((∃ s : ℕ, DeterministicTime R x t (space := s) (· = w)) ∧ bitSize w < 64 * ((wordsOf x).length + 2) ^ e ∧
    ∀ y, good y → bitSize y < 64 * w) ∧ w ≤ b ∧ t ≤ b

theorem Rooms.mono {α β : Type} [Enc α] [Enc β] {R e e'} {x : α} {good good' : β → Prop} {b b' : ℕ}
    (h : Rooms R e x good b) (he : e ≤ e') (imp : ∀ y, good' y → good y) (hb : b ≤ b') : Rooms R e' x good' b' :=
  have ⟨w, t, ⟨time, short, fits⟩, words, steps⟩ := h
  ⟨w, t, ⟨time, short.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) he)),
    fun y hy => fits y (imp y hy)⟩, words.trans hb, steps.trans hb⟩

/-- The room is a power of `u β`, if `u` is computed from the input and the outputs are polynomial in `u β`. -/
private theorem exists_rooms {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i}
    {good : ∀ i, β i → Prop} {u : ι → ℕ} (two : ∀ i, 2 ≤ u i) (hu : Poly (Tape.shown x fun i => leafCount (x i)) u)
    (small : Small ⟨ι, fun i => enc (x i), fun i => u i * leafCount (x i)⟩ β good) :
    ∃ᵈ (R : Tape.Source) (p : ℕ × ℕ), ∀ i b, bitSize (x i) ≤ b → Rooms R.det p.1 (x i) (good i) ((u i * b) ^ p.2) := by
  have large i : 2 ≤ u i * leafCount (x i) := (two i).trans (Nat.le_mul_of_pos_right _ (BinaryTree.size_pos _))
  obtain ⟨m, hm, outputs⟩ := small
  obtain ⟨d, bound⟩ := (hm.add (.const 1)).exists_le_pow large
  have input : Poly (Tape.shown x fun i => leafCount (x i)) x := ⟨.inp, .sz⟩
  have room := (hu.nat_mul input.un_leafCount.toPoly).nat_pow (.un_const d)
  obtain ⟨R, a, runs⟩ := room.exists_dtime_rounds .sz
  obtain ⟨e, digits⟩ := ((PBd.const 2).mul room.leafCount).exists_le
  refine ⟨R, (8 * e, d + 2 * (a.1 + a.2)), fun i b short => ?_⟩
  have size : leafCount (x i) ≤ b := (leafCount_le_length_bitsOf _).trans short
  have pos : 0 < leafCount (x i) := BinaryTree.size_pos _
  have base : 2 ≤ u i * b := (large i).trans (Nat.mul_le_mul_left _ size)
  refine ⟨_, _, ⟨⟨_, runs i⟩, ?digits, fun y hy => ?fits⟩, ?words, ?time⟩
  case digits =>
    have words : leafCount (x i) ≤ 64 * (wordsOf (x i)).length := by
      have : (wordsOf (x i)).length = ((bitsOf (x i)).length + 63) / 64 := Crypto.length_toWords _
      have := leafCount_le_length_bitsOf (x i)
      omega
    have eighth : leafCount (x i) + 2 ≤ ((wordsOf (x i)).length + 2) ^ 8 :=
      calc _ ≤ 2 ^ 7 * ((wordsOf (x i)).length + 2) := by omega
        _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left ..) 7)).trans_eq (pow_succ ..).symm
    calc _ < 2 * leafCount ((u i * leafCount (x i)) ^ d) := (Nat.lt_succ_self _).trans_eq (length_bitsOf _)
      _ ≤ (((wordsOf (x i)).length + 2) ^ 8) ^ e := (digits i).trans (Nat.pow_le_pow_left eighth e)
      _ ≤ _ := (pow_mul ..).ge.trans (Nat.le_mul_of_pos_left _ (by decide))
  case fits =>
    have length : bitSize y + 1 = 2 * leafCount y := length_bitsOf y
    have := outputs i y hy
    have : m i + 1 ≤ (u i * leafCount (x i)) ^ d := bound i
    omega
  case words =>
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ size) d).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..))
  case time =>
    calc _ ≤ (leafCount (x i) + 2) ^ (a.1 + a.2) := Machine.roundsAt_le_pow ..
      _ ≤ ((u i * b) ^ 2) ^ (a.1 + a.2) := Nat.pow_le_pow_left (by nlinarith [two i]) _
      _ ≤ _ := (pow_mul ..).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..))

/-- The correct answers of a rank-two oracle. -/
theorem exists_rooms_planes : ∃ᵈ (R : Tape.Source) (p : ℕ × ℕ), ∀ k (q : Query (EN k)) β, bitSize q ≤ β →
    Rooms R.det p.1 q (q.Correct (a0 (2 ^ k))) (β ^ p.2) := by
  obtain ⟨ca, short⟩ := exists_shortAnswers
  obtain ⟨R, p, rooms⟩ := exists_rooms (x := fun p : Σ k, Query (EN k) => p.2) (u := fun _ => 2)
    (good := fun p => p.2.Correct (a0 (2 ^ p.1))) (fun _ => le_rfl) (.const 2)
    (.of_le (PBd.sz.pow ca) fun p y correct =>
      (Nat.le_mul_of_pos_left _ two_pos).trans (short _ _ (isA0_a0 _) p.2 y (.inl correct)))
  refine ⟨R, (p.1, 2 * p.2), fun k q β le => (rooms ⟨k, q⟩ β le).mono le_rfl (fun _ => id) ?_⟩
  have two : 2 ≤ β := (two_le_bitSize (x := (q.data, q.x))).trans le
  exact (Nat.pow_le_pow_left (by nlinarith) _).trans_eq (pow_mul ..).symm

/-- The outputs of Approx. -/
theorem exists_rooms_approx : ∃ᵈ (R : Tape.Source) (p : ℕ × ℕ), ∀ k δ (U : LatData (EN k) (Fin δ)) (η : ℚ) β,
    2 ≤ δ → 0 < η → η ≤ 1 → bitSize (U, η) ≤ β →
      Rooms R.det p.1 (U, η) ((approx U η).Out ⊤) ((mStarOver Const.CR k δ η * β) ^ p.2) := by
  have degree {Γ : Ctx} {x : Γ.ι → Input} (hx : Poly Γ fun i => ((x i).U, (x i).η)) :=
    hx.fst.lat_degree fun i => two_pos.trans_le (x i).ok.two_le
  let Γ := Tape.shown (fun x : Input => (x.U, x.η)) fun x => leafCount (x.U, x.η)
  have given : Poly Γ fun x => (x.U, x.η) := ⟨.inp, .sz⟩
  have columns := Poly.num_DOf (degree given).toPoly given.fst.lat_rank given.snd Input.ok
  let Δ : Ctx := ⟨Input, fun x => enc (x.U, x.η), fun x => x.room * leafCount (x.U, x.η)⟩
  have input : Poly Δ fun x => (x.U, x.η) :=
    ⟨.inp, PBd.sz.of_le fun x => Nat.le_mul_of_pos_left _ (two_pos.trans_le (two_le_room x))⟩
  obtain ⟨R, p, rooms⟩ := exists_rooms (x := fun x : Input => (x.U, x.η)) (u := Input.room)
    (good := fun x => (approx x.U x.η).Out ⊤) two_le_room
    ((degree given).toPoly.nat_mul ((((Poly.const 2).nat_mul columns).nat_add (.const 1)).nat_pow
      (given.fst.lat_rank.un_pow 2)))
    (.approx_out (degree input) input.fst.lat_rank input.fst input.snd Input.ok (PBd.sz.of_le fun x =>
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (Nat.le_mul_of_pos_right _ (BinaryTree.size_pos _))))
  refine ⟨R, p, fun k δ U η β h₁ h₂ h₃ le => ?_⟩
  have ok : ParOk (2 ^ k, δ, η) := ⟨Nat.one_le_two_pow, h₁, h₂, h₃⟩
  exact (rooms ⟨k, δ, U, η, ok⟩ β le).mono le_rfl (fun _ => id)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (mul_pow_le_mStarOver ok)) _)

/-- The outputs of Find: the canonical filtration and a certificate. -/
theorem exists_rooms_find : ∃ᵈ (R : Tape.Source) (p : ℕ × ℕ), ∀ (Λ : ModuleLattice) β, bitSize Λ.data ≤ β →
    Rooms R.det p.1 Λ.data (Λ.findTwo.Out ⊤) ((samplingRank 1 Λ.n Λ.k * β) ^ p.2) := by
  obtain ⟨c, found⟩ := exists_findTwo_out
  let u (Λ : ModuleLattice) := (2 * Λ.query.k * Λ.query.n) ^ Λ.query.k ^ 2
  have two (Λ : ModuleLattice) : 2 ≤ u Λ :=
    (ModLat.two_le ⟨Λ.query, Λ.valid, Λ.one_le_k⟩).trans (Nat.le_self_pow (Nat.pow_pos Λ.one_le_k).ne' _)
  let Γ := Tape.shown ModuleLattice.data fun Λ => leafCount Λ.data
  have given : Poly Γ ModuleLattice.query := .filtQuery ⟨.inp, .sz⟩
  let Δ : Ctx := ⟨ModuleLattice, fun Λ => enc Λ.data, fun Λ => u Λ * leafCount Λ.data⟩
  have input : Poly Δ ModuleLattice.query := .filtQuery
    ⟨.inp, PBd.sz.of_le fun Λ => Nat.le_mul_of_pos_left _ (two_pos.trans_le (two Λ))⟩
  have chain := (Small.filtrationOf (Given.poly_G (FiltQuery.poly_q input)) fun Λ => Λ.valid.posDef).image
    (f := fun _ Y => Y.map basisRows) (Poly.var.list_map Poly.var.basisRows)
  have certificate : Small Δ (fun _ => List Bool) fun Λ π => leafCount π ≤ (u Λ * leafCount Λ.data) ^ c :=
    .of_le (PBd.sz.pow c) fun _ _ => id
  obtain ⟨R, p, rooms⟩ := exists_rooms (x := ModuleLattice.data) (u := u) (good := fun Λ => Λ.findTwo.Out ⊤) two
    ((((Poly.const 2).nat_mul given.un_filtQuery_k.toPoly).nat_mul (FiltQuery.poly_n given)).nat_pow
      (given.un_filtQuery_k.un_pow 2))
    ((chain.prod certificate).mono (by
      rintro Λ _ ⟨r, out, rfl⟩
      obtain ⟨short, accepted⟩ := found ⟨Λ.query, Λ.valid, Λ.one_le_k⟩ _ Λ.leafCount_query.le r out
      exact ⟨⟨_, accepted.eq _ Λ.one_le_k, rfl⟩, short.trans_eq (by rw [mul_pow (u Λ), mul_comm c, pow_mul])⟩))
  refine ⟨R, p, fun Λ β le => (rooms Λ β le).mono le_rfl (fun _ => id)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ?_) _)⟩
  have rank : Λ.k ^ Λ.k ^ 2 ≤ 2 ^ Λ.k ^ 4 :=
    (Nat.pow_le_pow_left Λ.k.lt_two_pow_self.le _).trans ((pow_mul ..).ge.trans
      (Nat.pow_le_pow_right two_pos (by nlinarith [Λ.one_le, Nat.pow_pos (n := 3) Λ.one_le])))
  simp only [u, Λ.query_k, samplingRank, one_mul]
  rw [mul_right_comm, mul_pow]
  exact Nat.mul_le_mul_left _ rank

end QL.Part3
