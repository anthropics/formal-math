/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Number.Rat
public import QL.Num.Rat.Height

/-! # Rational numbers with polynomially many digits

These numbers of digits add along a computation, while bit lengths are doubled at every step; so they give smaller
polynomials for the sizes of results. Unlike the heights `HtOn` and `Low` of sets and matrices, they are kept by
inversion. -/

public section

namespace QL

namespace LogHeightLE

variable {m : ℕ} {q : ℚ}

theorem of_leafCount (q : ℚ) : LogHeightLE (leafCount q) q := ⟨num_le_of_leafCount le_rfl, den_le_of_leafCount le_rfl⟩

theorem leafCount_le (h : LogHeightLE m q) : leafCount q ≤ 4 * m + 8 := by
  have := leafCount_nat_le_of_le h.num
  have := leafCount_nat_le_of_le h.den
  have := leafCount_int_le q.num
  rw [leafCount_rat]
  omega

end LogHeightLE

/-- The numbers of digits have a polynomial bound. -/
@[expose] def Brief (Γ : Ctx) (q : Γ.ι → ℚ) : Prop := Γ.Bdd fun i m => LogHeightLE m (q i)

namespace Brief

variable {Γ : Ctx} {p q : Γ.ι → ℚ} {n : Γ.ι → ℕ}

@[poly low] theorem of_poly (hq : Poly Γ q) : Brief Γ q := ⟨_, hq.leafCount, fun _ => .of_leafCount _⟩

local_rules [weaken] Brief

/-- The size of a result is bounded through its digits. -/
theorem resize (h : Brief Γ q) (hq : Poly Γ q) : Poly Γ q :=
  have ⟨_, hm, h⟩ := h
  hq.resize ((((PBd.const 4).mul hm).add (.const 8)).of_le fun i => (h i).leafCount_le)

@[poly] theorem natCast (hn : PBd Γ n) : Brief Γ fun i => n i :=
  ⟨_, hn.lg, fun i => .intCast (z := n i) (n i).lt_size_self.le⟩

@[poly] theorem const (c : ℕ) [c.AtLeastTwo] : Brief Γ fun _ => ofNat(c) :=
  ⟨_, .const c.size, fun _ => .intCast (z := c) c.lt_size_self.le⟩

@[poly] theorem one : Brief Γ fun _ => 1 := ⟨_, .const 0, fun _ => .intCast (z := 1) le_rfl⟩

@[poly] theorem neg (h : Brief Γ q) : Brief Γ fun i => -q i := h.imp fun _ _ => .neg

@[poly] theorem inv (h : Brief Γ q) : Brief Γ fun i => (q i)⁻¹ := h.imp fun _ _ => .inv

@[poly] theorem floor (h : Brief Γ q) : Brief Γ fun i => ⌊q i⌋ := h.imp fun _ _ => .floor

@[poly] theorem mul (h : Brief Γ p) (h' : Brief Γ q) : Brief Γ fun i => p i * q i :=
  h.map₂ h' (fun _ _ _ => .mul) .add

@[poly] theorem add (h : Brief Γ p) (h' : Brief Γ q) : Brief Γ fun i => p i + q i :=
  h.map₂ h' (fun _ _ _ => .add) fun hm hn => (hm.add hn).add (.const 1)

@[poly] theorem div (h : Brief Γ p) (h' : Brief Γ q) : Brief Γ fun i => p i / q i := by
  simpa only [div_eq_mul_inv] using h.mul h'.inv

@[poly] theorem sub (h : Brief Γ p) (h' : Brief Γ q) : Brief Γ fun i => p i - q i := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

@[poly] theorem pow (h : Brief Γ q) (hn : PBd Γ n) : Brief Γ fun i => q i ^ n i :=
  h.map (fun _ _ h => h.pow _) hn.mul

@[poly] theorem max (h : Brief Γ p) (h' : Brief Γ q) : Brief Γ fun i => max (p i) (q i) :=
  (h.and h').imp fun _ _ h => max_rec' _ h.1 h.2

@[poly high] theorem two_pow (hn : PBd Γ n) : Brief Γ fun i => 2 ^ n i :=
  ⟨_, hn, fun i => by simpa using LogHeightLE.intCast (m := n i) (z := 2 ^ n i) (by simp)⟩

theorem log (h : Brief Γ q) (b : ℕ) : PBd Γ fun i => Nat.log b ⌊q i⌋₊ :=
  have ⟨_, hm, h⟩ := h
  hm.of_le fun i => (h i).log_le b

protected theorem ceilLog (h : Brief Γ q) : PBd Γ fun i => ceilLog (q i) :=
  have ⟨_, hm, h⟩ := h
  hm.of_le fun i => (h i).ceilLog_le

end Brief

end QL
