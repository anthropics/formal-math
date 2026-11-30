/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Notions
public import Crypto.Words.LenExpr
public import Crypto.Words.Weight
import Crypto.Words.Memory

/-! # Polynomially bounded functions -/

namespace Crypto

public theorem poly_pos (c n : ℕ) : 0 < poly c n := by cases c <;> simp [poly]

/-- The bound `poly c` grows with its argument. -/
public theorem poly_mono (c : ℕ) : Monotone (poly c) := fun _ _ h => Nat.add_le_add_right (Nat.pow_le_pow_left h c) c

/-- Polynomially bounded: `f n ≤ a (n + 1) ^ d`. -/
@[expose] public def PolyBd (f : ℕ → ℕ) : Prop := ∃ a d, ∀ n, f n ≤ a * (n + 1) ^ d

namespace PolyBd

public theorem const (k : ℕ) : PolyBd fun _ => k := ⟨k, 0, fun n => by simp⟩

public theorem var : PolyBd fun n => n := ⟨1, 1, fun n => by simp⟩

public theorem of_le {f g : ℕ → ℕ} (hg : PolyBd g) (h : ∀ n, f n ≤ g n) : PolyBd f :=
  hg.imp fun _ ⟨d, hd⟩ => ⟨d, fun n => (h n).trans (hd n)⟩

public theorem add {f g : ℕ → ℕ} (hf : PolyBd f) (hg : PolyBd g) : PolyBd fun n => f n + g n := by
  obtain ⟨a, d, ha⟩ := hf; obtain ⟨b, e, hb⟩ := hg
  refine ⟨a + b, d + e, fun n => ?_⟩
  have h1 : (n + 1) ^ d ≤ (n + 1) ^ (d + e) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (n + 1) ^ e ≤ (n + 1) ^ (d + e) := Nat.pow_le_pow_right (by omega) (by omega)
  have := ha n; have := hb n
  nlinarith

public theorem mul {f g : ℕ → ℕ} (hf : PolyBd f) (hg : PolyBd g) : PolyBd fun n => f n * g n := by
  obtain ⟨a, d, ha⟩ := hf; obtain ⟨b, e, hb⟩ := hg
  exact ⟨a * b, d + e, fun n => by rw [pow_add]; nlinarith [ha n, hb n, Nat.zero_le (f n), Nat.zero_le (b * (n+1)^e)]⟩

public theorem pow {f : ℕ → ℕ} (hf : PolyBd f) (k : ℕ) : PolyBd fun n => f n ^ k := by
  obtain ⟨a, d, ha⟩ := hf
  exact ⟨a ^ k, d * k, fun n => by rw [pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left (ha n) k⟩

/-- Word counts, quotients, truncated differences and address weights stay below their argument. -/
public theorem words {f : ℕ → ℕ} (hf : PolyBd f) : PolyBd fun n => Crypto.words (f n) :=
  hf.of_le fun _ => words_le _

public theorem tsub {f : ℕ → ℕ} (hf : PolyBd f) (g : ℕ → ℕ) : PolyBd fun n => f n - g n :=
  hf.of_le fun _ => Nat.sub_le _ _

public theorem max {f g : ℕ → ℕ} (hf : PolyBd f) (hg : PolyBd g) : PolyBd fun n => Max.max (f n) (g n) :=
  (hf.add hg).of_le fun _ => by omega

public theorem ite {f g : ℕ → ℕ} {c : ℕ → Prop} [DecidablePred c] (hf : PolyBd f) (hg : PolyBd g) :
    PolyBd fun n => if c n then f n else g n :=
  (hf.max hg).of_le fun n => by split <;> simp

public theorem comp {f g : ℕ → ℕ} (hf : PolyBd f) (hg : PolyBd g) : PolyBd fun n => f (g n) :=
  have ⟨a, d, h⟩ := hf
  ((const a).mul ((hg.add (const 1)).pow d)).of_le fun n => h (g n)

public theorem wt {f : ℕ → ℕ} (hf : PolyBd f) : PolyBd fun n => Prog.wt (f n) :=
  ((const 1).add hf).of_le fun _ => (Prog.wt_eq _).trans_le (Nat.add_le_add_left (Prog.awt_le_self _) 1)

public theorem awt {f : ℕ → ℕ} (hf : PolyBd f) : PolyBd fun n => Prog.awt (f n) := hf.of_le fun _ => Prog.awt_le_self _

/-- A sum over a fixed list of polynomially bounded terms is polynomially bounded. -/
public theorem sum {ι : Type} (l : List ι) {g : ι → ℕ → ℕ} (h : ∀ i ∈ l, PolyBd (g i)) :
    PolyBd fun n => (l.map fun i => g i n).sum := by
  induction l with
  | nil => simpa using const 0
  | cons i l ih =>
    simpa [List.map_cons, List.sum_cons] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

public theorem finsum {ι : Type} (s : Finset ι) {g : ℕ → ι → ℕ} (h : ∀ i, PolyBd (g · i)) :
    PolyBd fun n => ∑ i ∈ s, g n i := by
  simpa only [Finset.sum_map_toList] using sum s.toList (g := fun i n => g n i) fun i _ => h i

public theorem finsup {ι : Type} (s : Finset ι) {g : ℕ → ι → ℕ} (h : ∀ i, PolyBd (g · i)) :
    PolyBd fun n => s.sup (g n) :=
  (finsum s h).of_le fun _ => Finset.sup_le fun _ hi => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi

public theorem poly_comp {f : ℕ → ℕ} (hf : PolyBd f) (c : ℕ) : PolyBd fun n => poly c (f n) :=
  (hf.pow c).add (const c)

public protected theorem poly (c : ℕ) : PolyBd fun n => poly c n := var.poly_comp c

/-- Every polynomial bound is below some `poly D`. -/
public theorem le_poly {f : ℕ → ℕ} (hf : PolyBd f) : ∃ D, ∀ n, f n ≤ poly D n := by
  obtain ⟨a, d, h⟩ := hf
  refine ⟨d + 1 + a * (a * 2 ^ d + 1) ^ d, fun n => (h n).trans ?_⟩
  rcases le_or_gt n (a * 2 ^ d) with hn | hn
  · calc a * (n + 1) ^ d ≤ a * (a * 2 ^ d + 1) ^ d := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) d)
      _ ≤ d + 1 + a * (a * 2 ^ d + 1) ^ d := Nat.le_add_left _ _
      _ ≤ _ := Nat.le_add_left _ _
  · calc a * (n + 1) ^ d ≤ a * (2 * n) ^ d := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) d)
      _ = a * 2 ^ d * n ^ d := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ n * n ^ d := Nat.mul_le_mul_right _ hn.le
      _ = n ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ n ^ (d + 1 + a * (a * 2 ^ d + 1) ^ d) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
      _ ≤ _ := Nat.le_add_right _ _

open Lean Meta in
/-- The goals that `poly_bd` leaves of `g`. -/
public meta partial def reduce (g : MVarId) : MetaM (List MVarId) := do
  let (_, g) ← g.intros
  g.withContext <| withReducible do
  if ← g.assumptionCore then return []
  let .app (.const bound _) f ← whnfR (← instantiateMVars (← g.getType)) | return [g]
  let .lam _ _ b _ ← etaExpand f | return [g]
  let b := b.headBeta
  let names := [(``HAdd.hAdd, `add), (``HMul.hMul, `mul), (``HPow.hPow, `pow), (``HDiv.hDiv, `div),
    (``HSub.hSub, `tsub), (``Crypto.poly, `poly_comp), (`Finset.sum, `finsum), (`Finset.sup, `finsup)]
  let thm := bound ++ if !b.hasLooseBVars && bound == ``PolyBd then `const else match b.getAppFn with
    | .const c _ => (names.lookup c).getD (.mkSimple c.getString!)
    | _ => `var
  unless (← getEnv).contains thm do return [g]
  let some gs ← observing? (g.apply (mkConst thm)) | return [g]
  gs.flatMapM reduce

open Lean Elab Tactic in
/-- Close `PolyBd fun n => …` by hypotheses and by `PolyBd.f` for an application of `f`; the same for another kind of
bound with such rules. -/
scoped elab "poly_bd" : tactic => do setGoals (← (← getUnsolvedGoals).flatMapM (reduce ·))

end PolyBd

/-- The bound `poly c` as a length expression. -/
public protected abbrev LenExpr.poly (c : ℕ) : LenExpr := .add (.pow .var c) (.const c)

public theorem LenExpr.eval_poly (n c : ℕ) : (LenExpr.poly c).eval n = poly c n := rfl

open scoped PolyBd in
public theorem LenExpr.polyBd_peak (e : LenExpr) : PolyBd fun n => e.peak n := by
  induction e <;> simp only [peak, Magnitude.pow_nat] <;> poly_bd

/-- Every length expression is polynomially bounded. -/
public theorem LenExpr.polyBd (e : LenExpr) : PolyBd e.eval := e.polyBd_peak.of_le e.eval_le_peak

public theorem PolyBd.peak (e : LenExpr) {f : ℕ → ℕ} (hf : PolyBd f) : PolyBd fun n => e.peak (f n) :=
  e.polyBd_peak.comp hf

public theorem PolyBd.eval (e : LenExpr) {f : ℕ → ℕ} (hf : PolyBd f) : PolyBd fun n => e.eval (f n) :=
  e.polyBd.comp hf

end Crypto
