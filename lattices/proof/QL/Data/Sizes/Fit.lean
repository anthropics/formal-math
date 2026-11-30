/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Given.Arguments
public import QL.Num.Nat.Pow
public import QL.Data.Sizes.Log
public import QL.Poly.Given.Hidden
public import QL.Poly.Bound.Scale

/-! # Bounds up to a polynomial factor -/

public section

namespace QL

section

variable {Γ : Ctx} {M M' A B : Γ.ι → ℕ∞} {m n T : Γ.ι → ℕ} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
  {P P' : ∀ i, α i → Prop} {Q : ∀ i, β i → Prop} {R R' : Γ.ι → Prop}

/-- `A = O((M + 1) · poly)` -/
@[expose] def FitM (Γ : Ctx) (M A : Γ.ι → ℕ∞) : Prop := Γ.Bdd fun i K => A i ≤ K * (M i + 1)

/-- The same for a natural number. -/
@[expose] def Fit (Γ : Ctx) (M : Γ.ι → ℕ∞) (n : Γ.ι → ℕ) : Prop := FitM Γ M fun i => n i

/-- The objects of which `P` holds have size `O((M + 1) · poly)`. -/
@[expose] def FitAll (Γ : Ctx) (M : Γ.ι → ℕ∞) (α : Γ.ι → Type) [∀ i, Enc (α i)] (P : ∀ i, α i → Prop) : Prop :=
  Γ.Bdd fun i K => ∀ a, P i a → (leafCount a : ℕ∞) ≤ K * (M i + 1)

namespace FitM

theorem of_le_succ (h : ∀ i, A i ≤ M i + 1) : FitM Γ M A := ⟨_, .const 1, by simpa using h⟩

theorem of_le_self (h : ∀ i, A i ≤ M i) : FitM Γ M A := of_le_succ fun i => (h i).trans le_self_add

theorem refl : FitM Γ M M := of_le_self fun _ => le_rfl

theorem top : FitM Γ (fun _ => ⊤) A := of_le_self fun _ => le_top

theorem of_bd (h : PBd Γ n) : FitM Γ M fun i => n i := ⟨_, h, fun _ => le_scale ..⟩

theorem of_le (h : FitM Γ M B) (e : ∀ i, A i ≤ B i) : FitM Γ M A := h.imp fun i _ => (e i).trans

theorem mono (h : FitM Γ M A) (h' : FitM Γ M' M) : FitM Γ M' A :=
  h.map₂ h' (fun _ _ _ le le' => le.trans (scale_scale le')) fun hK hL => hK.mul (hL.add (.const 1))

theorem mono_le (h : FitM Γ M A) (e : ∀ i, M i ≤ M' i) : FitM Γ M' A :=
  h.imp fun i _ le => le.trans (by gcongr; exact e i)

theorem add (h : FitM Γ M A) (h' : FitM Γ M B) : FitM Γ M fun i => A i + B i :=
  h.map₂ h' (fun _ _ _ le le' => (add_le_add le le').trans_eq (scale_add ..)) .add

theorem max (h : FitM Γ M A) (h' : FitM Γ M B) : FitM Γ M fun i => max (A i) (B i) :=
  (h.and h').imp fun _ _ le => max_le le.1 le.2

theorem mul (hm : PBd Γ m) (h : FitM Γ M A) : FitM Γ M fun i => m i * A i :=
  h.map (fun _ _ le => (mul_le_mul_right le _).trans_eq (by push_cast; ring)) hm.mul

theorem scale (hm : PBd Γ m) : FitM Γ M fun i => m i * (M i + 1) := ⟨_, hm, fun _ => le_rfl⟩

local_rules [le, weaken, weakenSub] FitM

/-- One factor serves for all values of a small object. -/
theorem of_ext {M A : (Γ.ext α P).ι → ℕ∞} (h : FitM (Γ.ext α P) M A) (hs : Small Γ α P) :
    ∃ K, PBd Γ K ∧ ∀ p, A p ≤ K p.1 * (M p + 1) :=
  have ⟨K, hK, le⟩ := Ctx.Bdd.of_ext h hs
  ⟨K, hK, fun p => le p.1 p.2.1 p.2.2⟩

theorem of_hid {α : Γ.ι → Type} {P : ∀ i, α i → Prop} {M A : (Γ.hid α P).ι → ℕ∞} (h : FitM (Γ.hid α P) M A) :
    ∃ K, PBd Γ K ∧ ∀ p, A p ≤ K p.1 * (M p + 1) := h.of_ext .hid

/-- The bound at an object `a i` that is small; nothing need compute it. -/
theorem inst {M A : (Γ.ext α P).ι → ℕ∞} (h : FitM (Γ.ext α P) M A) (hs : Small Γ α P) {a : ∀ i, α i}
    (ha : ∀ i, P i (a i)) :
    FitM Γ (fun i => M ⟨i, a i, ha i⟩) fun i => A ⟨i, a i, ha i⟩ :=
  (Ctx.Bdd.of_ext h hs).imp fun i _ le => le _ (ha i)

theorem cases (hR : ∀ i, R i ∨ R' i) (h : FitM (Γ.sub R) (fun p => M p.1) fun p => A p.1)
    (h' : FitM (Γ.sub R') (fun p => M p.1) fun p => A p.1) : FitM Γ M A :=
  (h.of_sub.and h'.of_sub).imp fun i _ le => (hR i).elim le.1 le.2

end FitM

/-! The rules whose arithmetic is that of natural numbers. -/

namespace Fit

theorem of_nat_le (h : ∀ i, n i ≤ T i + 1) : Fit Γ (fun i => T i) n :=
  FitM.of_le_succ fun i => by exact_mod_cast h i

theorem refl : Fit Γ (fun i => n i) n := FitM.refl

theorem of_bd (h : PBd Γ n) : Fit Γ M n := FitM.of_bd h

theorem const (c : ℕ) : Fit Γ M fun _ => c := of_bd (.const c)

theorem of_le (h : Fit Γ M n) (e : ∀ i, m i ≤ n i) : Fit Γ M m := FitM.of_le h fun i => Nat.cast_le.2 (e i)

theorem trans (h : Fit Γ (fun i => T i) n) (h' : Fit Γ M T) : Fit Γ M n := h.mono h'

theorem add (h : Fit Γ M m) (h' : Fit Γ M n) : Fit Γ M fun i => m i + n i :=
  (FitM.add h h').of_le fun _ => (Nat.cast_add ..).le

theorem max (h : Fit Γ M m) (h' : Fit Γ M n) : Fit Γ M fun i => max (m i) (n i) :=
  (FitM.max h h').of_le fun _ => Nat.mono_cast.map_max.le

theorem mul (hm : PBd Γ m) (h : Fit Γ M n) : Fit Γ M fun i => m i * n i :=
  (FitM.mul hm h).of_le fun _ => (Nat.cast_mul ..).le

theorem mul_right (h : Fit Γ M n) (hm : PBd Γ m) : Fit Γ M fun i => n i * m i :=
  (h.mul hm).of_le fun _ => (mul_comm ..).le

theorem succ (h : Fit Γ M n) : Fit Γ M fun i => n i + 1 := h.add (const 1)

theorem scale (hm : PBd Γ m) : Fit Γ (fun i => T i) fun i => m i * (T i + 1) := refl.succ.mul hm

local_rules [le, weaken, weakenSub] Fit

/-- The bound in natural numbers. -/
theorem exists_nat (h : Fit Γ (fun i => T i) n) : Γ.Bdd fun i K => n i ≤ K * (T i + 1) :=
  Ctx.Bdd.imp (show FitM .. from h) fun _ _ le => by exact_mod_cast le

theorem of_nat {K} (hK : PBd Γ K) (h : ∀ i, n i ≤ K i * (T i + 1)) : Fit Γ (fun i => T i) n :=
  ⟨K, hK, fun i => by dsimp only; exact_mod_cast h i⟩

theorem bd (h : Fit Γ (fun i => T i) n) (hT : PBd Γ T) : PBd Γ n :=
  have ⟨_, hK, h⟩ := h.exists_nat
  (hK.mul (hT.add (.const 1))).of_le h

/-- A list of short members is about as long as its number of members. -/
theorem list {l : ∀ i, List (α i)} (small : Small Γ α P) (h : Fit Γ M n)
    (e : ∀ i, (l i).length ≤ n i ∧ ∀ x ∈ l i, P i x) : Fit Γ M fun i => leafCount (l i) :=
  have ⟨_, hm, le⟩ := small
  (h.mul_right hm).succ.of_le fun i =>
    (leafCount_le_mul fun x hx => le i x ((e i).2 x hx)).trans (by gcongr; exact (e i).1)

end Fit

namespace FitAll

theorem of_fitM (h : FitM Γ M A) (e : ∀ i a, P i a → leafCount a ≤ A i) : FitAll Γ M α P :=
  h.imp fun i _ le a ha => (e i a ha).trans le

theorem of_fit (h : Fit Γ M n) (e : ∀ i a, P i a → leafCount a ≤ n i) : FitAll Γ M α P :=
  of_fitM h fun i a ha => Nat.cast_le.2 (e i a ha)

theorem top : FitAll Γ (fun _ => ⊤) α P := of_fitM .refl fun _ _ _ => le_top

theorem of_small (h : Small Γ α P) : FitAll Γ M α P :=
  h.imp fun _ _ le a ha => (Nat.cast_le.2 (le a ha)).trans (le_scale ..)

theorem mono (h : FitAll Γ M α P) (e : ∀ i a, P' i a → P i a) : FitAll Γ M α P' :=
  h.imp fun i _ le a ha => le a (e i a ha)

/-- Every object is at most as large as one of which `P` holds. -/
theorem of_size (h : FitAll Γ M α P) (e : ∀ i b, Q i b → ∃ a, P i a ∧ leafCount b ≤ leafCount a) : FitAll Γ M β Q :=
  h.imp fun i _ le b hb => (e i b hb).elim fun a ha => (Nat.cast_le.2 ha.2).trans (le a ha.1)

theorem fit (h : FitAll Γ M α P) {a : ∀ i, α i} (ha : ∀ i, P i (a i)) : Fit Γ M fun i => leafCount (a i) :=
  h.imp fun i _ le => le _ (ha i)

local_rules [le, weaken] FitAll

/-- The size of an object that is hidden. -/
theorem var (h : FitAll Γ M α P) : Fit (Γ.hid α P) (fun p => M p.1) fun p => leafCount p.2.1.val :=
  have ⟨_, hK, h⟩ := h
  ⟨_, hK.weaken, fun p => h _ _ p.2.2⟩

theorem of_hid (h : Fit (Γ.hid α P) (fun p => M p.1) fun p => leafCount p.2.1.val) : FitAll Γ M α P :=
  have ⟨K, hK, h⟩ := h.of_hid
  ⟨K, hK, fun i a ha => h ⟨i, ⟨a⟩, ha⟩⟩

theorem or (h : FitAll Γ M α P) (h' : FitAll Γ M α P') : FitAll Γ M α fun i a => P i a ∨ P' i a :=
  (h.and h').imp fun _ _ le a ha => ha.elim (le.1 a) (le.2 a)

/-- Objects that find room when some small object is given. -/
theorem of_ext {Q : ∀ p : (Γ.ext α P).ι, β p.1 → Prop} (h : FitAll (Γ.ext α P) (fun p => M p.1) (fun p => β p.1) Q)
    (hs : Small Γ α P) : FitAll Γ M β fun i b => ∃ a ha, Q ⟨i, a, ha⟩ b :=
  (Ctx.Bdd.of_ext h hs).imp fun _ _ le b ⟨a, ha, hb⟩ => le a ha b hb

end FitAll

end

/-! ## Bounds up to a factor that is polynomial in a size and a logarithm -/

variable {Γ : Ctx} {T n : Γ.ι → ℕ} {M : Γ.ι → ℕ∞}

theorem Fit.log2 (h : Fit Γ (fun i => T i) n) (lg : PBd Γ fun i => (T i).log2) : PBd Γ fun i => (n i).log2 :=
  have ⟨_, hK, h⟩ := h.exists_nat
  (hK.lg.add (lg.add (.const 1))).of_le fun i => Nat.log2_le_add (h i)

theorem Fit.log2_fit (h : Fit Γ (fun i => T i) n) (lg : Fit Γ M fun i => (T i).log2) : Fit Γ M fun i => (n i).log2 :=
  have ⟨_, hK, h⟩ := h.exists_nat
  ((Fit.of_bd hK.lg).add lg.succ).of_le fun i => Nat.log2_le_add (h i)

/-- The time of a loop whose rounds are charged nothing. -/
theorem Fit.sum_map_zero {α : Γ.ι → Type} {l : ∀ i, List (α i)} : Fit Γ M fun i => ((l i).map fun _ => 0).sum :=
  (Fit.const 0).of_le (by simp)

/-- The polynomial factors of two bounds as one power. -/
theorem Fit.exists_pow₂ {T' n' : Γ.ι → ℕ} (h : Fit Γ (fun i => T i) n) (h' : Fit Γ (fun i => T' i) n') :
    ∃ᵈ c : ℕ, ∀ i, n i ≤ (T i + 1) * (Γ.sz i + 2) ^ c ∧ n' i ≤ (T' i + 1) * (Γ.sz i + 2) ^ c := by
  obtain ⟨K, hK, le⟩ := h.exists_nat
  obtain ⟨K', hK', le'⟩ := h'.exists_nat
  obtain ⟨c, hc⟩ := (hK.add hK').exists_le
  have up i {k a b : ℕ} (hk : k ≤ K i + K' i) (ha : a ≤ k * b) : a ≤ b * (Γ.sz i + 2) ^ c :=
    ha.trans ((Nat.mul_comm ..).trans_le (Nat.mul_le_mul_left b (hk.trans (hc i))))
  exact ⟨c, fun i => ⟨up i le_self_add (le i), up i le_add_self (le' i)⟩⟩

/-- The polynomial factor as a power. -/
theorem Fit.exists_pow (h : Fit Γ (fun i => T i) n) : ∃ᵈ c : ℕ, ∀ i, n i ≤ (T i + 1) * (Γ.sz i + 2) ^ c :=
  have ⟨c, hc⟩ := h.exists_pow₂ h
  ⟨c, fun i => (hc i).1⟩

end QL
