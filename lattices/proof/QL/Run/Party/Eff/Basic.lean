/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Runs.Basic
public import QL.Text.Party.Pi
public import QL.Data.Real.Basic
public import QL.Run.Party.Runs.Queries
import QL.Poly.Tactic.Reuse.Keep
import QL.Run.Short.Lists
import QL.Prob.Uniform.Coins

/-! # Efficient parties and samplers: the judgments `EffI` and `Eff`, and their rules for the tactic `poly`

The mode `ex i` says whether the law is attained exactly (`true`) or within `2^-L` for every `L`, in time polynomial in
`L` too. -/

public section

namespace QL

namespace Cryptography

open Process

/-- Exact laws. -/
abbrev exact {ι : Type} : ι → Bool := fun _ => true

/-- The error that is allowed at the precision `L`. -/
@[expose] noncomputable def err (ex : Bool) (L : ℕ) : ℝ := bif ex then 0 else 1 / 2 ^ L

theorem err_nonneg (ex L) : 0 ≤ err ex L := by cases ex <;> simp [err]

theorem err_succ (ex L) : err ex (L + 1) + err ex (L + 1) ≤ err ex L := by
  cases ex <;> simp [err, pow_succ, ← two_mul]

theorem err_add (ex L) {n b : ℕ} (h : n.size ≤ b) : n * err ex (L + b) ≤ err ex L := by
  cases ex
  · have : (n : ℝ) ≤ 2 ^ b := mod_cast (Nat.size_le.1 h).le
    simp only [err, Bool.cond_false, pow_add]
    field_simp
    exact this
  · simp [err]

end Cryptography

open Cryptography Process

/-- The parties `t i` are carried out in probabilistic polynomial time, as long as the answers lie in `ans i`. -/
@[expose, poly_judgment]
def EffI (Γ : Ctx) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
    (ex : Γ.ι → Bool) (ans : ∀ i, AllowedAnswers (S i)) (t : ∀ i, Process (S i) (β i)) : Prop :=
  ∃ u : ∀ p : Γ.prec.ι, Process (S p.1) (β p.1), Runs Γ.prec (fun p => ans p.1) u ∧
    ∀ p, Process.Near (ans p.1) (err (ex p.1) p.2.1.n) (u p) (t p.1)

/-- The laws `K i` are sampled in probabilistic polynomial time. -/
@[expose, poly_judgment]
def Eff (Γ : Ctx) {β : Γ.ι → Type} [∀ i, Enc (β i)] (ex : Γ.ι → Bool) (K : ∀ i, PMF (β i)) : Prop :=
  EffI Γ (S := fun _ => silent) ex (fun _ => ⊤) fun i => lift (K i)

variable {Γ Δ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)]
  {α β σ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (σ i)] {ex : Γ.ι → Bool}
  {ans : ∀ i, AllowedAnswers (S i)} {P : ∀ i, α i → Prop} {R R' : Γ.ι → Prop}

namespace EffI

variable {t t' : ∀ i, Process (S i) (β i)}

/-- The party at a precision that is computed, in a situation that is computed. -/
theorem prec (h : EffI Γ ex ans t) {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) {L : Δ.ι → ℕ} (hL : PolyU Δ L) :
    ∃ u : ∀ j, Process (S (φ j)) (β (φ j)), Runs Δ (fun j => ans (φ j)) u ∧
      ∀ j, Process.Near (ans (φ j)) (err (ex (φ j)) (L j)) (u j) (t (φ j)) :=
  have ⟨_, hu, e⟩ := h
  ⟨_, hu.le (hφ.cut (α := fun _ => UnaryNumber) hL fun _ => trivial), fun j => e ⟨φ j, ⟨L j⟩, trivial⟩⟩

/-- The same for parties `k i a` that are efficient for the objects `a` with `P i a`. -/
theorem prec_ext {k : ∀ i, α i → Process (S i) (β i)}
    (h : EffI (Γ.ext α P) (fun p => ex p.1) (fun p => ans p.1) fun p => k p.1 p.2.1) {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ)
    {L : Δ.ι → ℕ} (hL : PolyU Δ L) : ∃ g : ∀ j, α (φ j) → Process (S (φ j)) (β (φ j)),
      Runs (Δ.ext (fun j => α (φ j)) fun j => P (φ j)) (fun p => ans (φ p.1)) (fun p => g p.1 p.2.1) ∧
        ∀ j a, P (φ j) a → Process.Near (ans (φ j)) (err (ex (φ j)) (L j)) (g j a) (k (φ j) a) := by
  obtain ⟨v, runs, near⟩ := h.prec (Δ := Δ.ext (fun j => α (φ j)) fun j => P (φ j))
    hφ.under hL.weaken
  obtain ⟨g, rfl⟩ := Ctx.exists_curry (fun j => k (φ j)) v
  exact ⟨g, runs, fun j a h => near ⟨j, a, h⟩⟩

theorem of_runs (h : Runs Γ ans t) : EffI Γ ex ans t :=
  ⟨fun p => t p.1, h.le Ctx.Le.refl.ext, fun _ => .refl (err_nonneg ..)⟩

/-- A party that behaves alike. -/
theorem same (h : EffI Γ ex ans t) (e : ∀ i, Process.Near (ans i) 0 (t i) (t' i)) : EffI Γ ex ans t' :=
  have ⟨u, hu, e'⟩ := h; ⟨u, hu, fun p => ((e' p).trans (e p.1)).mono (add_zero _).le⟩

/-- Other answers, which are among the old ones for the queries that occur. -/
theorem anti_asked {ans₁ : ∀ i, AllowedAnswers (S i)} (h : EffI Γ ex ans t)
    (e : ∀ i q, (t i).Asked (ans₁ i) q → ∀ a, ans₁ i q a → ans i q a) : EffI Γ ex ans₁ t :=
  have ⟨u, hu, e'⟩ := h
  ⟨u, hu.anti_asked fun p q o => e _ q (((e' p).anti_asked (e _)).asked q o), fun p => (e' p).anti_asked (e _)⟩

theorem anti {ans₁ : ∀ i, AllowedAnswers (S i)} (h : EffI Γ ex ans t) (e : ∀ i q a, ans₁ i q a → ans i q a) :
    EffI Γ ex ans₁ t :=
  h.anti_asked fun i q _ => e i q

/-- A party that is approximated by efficient parties. -/
theorem limit' {u : ∀ p : Γ.prec.ι, Process (S p.1) (β p.1)} (h : EffI Γ.prec (fun p => ex p.1) (fun p => ans p.1) u)
    (e : ∀ p, Process.Near (ans p.1) (err (ex p.1) p.2.1.n) (u p) (t p.1)) : EffI Γ ex ans t := by
  have hL : PolyU Γ.prec fun p => p.2.1.n + 1 := polyU_prec.un_succ
  obtain ⟨v, runs, near⟩ :=
    h.prec (Ctx.Le.refl.ext.cut (α := fun _ => UnaryNumber) (x := fun p => ⟨p.2.1.n + 1⟩) hL fun _ => trivial) hL
  exact ⟨v, runs, fun p => ((near p).trans (e _)).mono (err_succ ..)⟩

theorem limit {u : ∀ p : Γ.prec.ι, Process (S p.1) (β p.1)} (h : EffI Γ.prec (fun _ => false) (fun p => ans p.1) u)
    (e : ∀ p, Process.Near (ans p.1) (1 / 2 ^ p.2.1.n) (u p) (t p.1)) : EffI Γ (fun _ => false) ans t := limit' h e

@[poly] theorem ret {a : ∀ i, β i} (h : Poly Γ a) : EffI Γ ex ans fun i => .ret (a i) := of_runs (.ret h)

@[poly] theorem pure_do {a : ∀ i, β i} (h : Poly Γ a) : EffI Γ ex ans fun i => pure (a i) := ret h

@[poly] theorem lift {K : ∀ i, PMF (β i)} (h : Eff Γ ex K) : EffI Γ ex ans fun i => lift (K i) :=
  have ⟨_, hu, e⟩ := h; ⟨_, hu.silent, fun p => (e p).silent⟩

@[poly] theorem query {q : ∀ i, (S i).Query} (h : PolyT Γ fun i => InterfaceCode.q (q i))
    (hs : Small Γ (fun i => (S i).Answer (q i)) fun i => ans i (q i)) : EffI Γ ex ans fun i => query (q i) :=
  of_runs (.query h hs)

theorem bind' {u : ∀ i, Process (S i) (α i)} {k : ∀ i, α i → Process (S i) (β i)} (h : EffI Γ ex ans u)
    (hP : ∀ i a, (u i).CanReturn (ans i) a → P i a)
    (hk : EffI (Γ.ext α P) (fun p => ex p.1) (fun p => ans p.1) fun p => k p.1 p.2.1) :
    EffI Γ ex ans fun i => (u i).bind (k i) := by
  have hL : PolyU Γ.prec fun p => p.2.1.n + 1 := polyU_prec.un_succ
  obtain ⟨u', first, near⟩ := h.prec Ctx.Le.refl.ext hL
  obtain ⟨g, second, near'⟩ := hk.prec_ext Ctx.Le.refl.ext hL
  have valid (p a) (o : (u' p).CanReturn (ans p.1) a) : P p.1 a := hP _ _ ((near p).out _ o)
  exact ⟨fun p => (u' p).bind (g p), first.bind valid second fun _ _ _ => rfl,
    fun p => ((near p).bind fun a o => near' p a (valid p a o)).mono (err_succ ..)⟩

/-- The size of the outputs is also bounded through their type. -/
theorem byType (hs : Small Γ β fun _ _ => True) (h : EffI Γ ex ans t) : EffI Γ ex ans t :=
  have ⟨u, runs, near⟩ := h
  ⟨u, runs.byType hs.weaken, near⟩

@[poly] theorem bind {u : ∀ i, Process (S i) (α i)} {k : ∀ i, α i → Process (S i) (β i)} (h : EffI Γ ex ans u)
    (hk : EffI (Γ.ext α fun i => (u i).CanReturn (ans i)) (fun p => ex p.1) (fun p => ans p.1) fun p => k p.1 p.2.1) :
    EffI Γ ex ans fun i => (u i).bind (k i) := bind' h (fun _ _ o => o) hk

@[poly] theorem bind_do {u : ∀ i, Process (S i) (α i)} {k : ∀ i, α i → Process (S i) (β i)} (h : EffI Γ ex ans u)
    (hk : EffI (Γ.ext α fun i => (u i).CanReturn (ans i)) (fun p => ex p.1) (fun p => ans p.1) fun p => k p.1 p.2.1) :
    EffI Γ ex ans fun i => u i >>= k i := bind h hk

@[poly] theorem map_do {u : ∀ i, Process (S i) (α i)} {f : ∀ i, α i → β i} (h : EffI Γ ex ans u)
    (hf : Poly (Γ.ext α fun i => (u i).CanReturn (ans i)) fun p => f p.1 p.2.1) : EffI Γ ex ans fun i => f i <$> u i :=
  bind h (ret hf)

@[poly] theorem draw {K : ∀ i, PMF (α i)} {k : ∀ i, α i → Process (S i) (β i)} (h : Eff Γ ex K)
    (hk : EffI (Γ.ext α fun i a => a ∈ (K i).support) (fun p => ex p.1) (fun p => ans p.1) fun p => k p.1 p.2.1) :
    EffI Γ ex ans fun i => .draw (K i) (k i) := bind' (lift h) (fun _ _ => out_lift.1) hk

theorem cond {c : Γ.ι → BinaryTree} (hc : Computes Γ c) (hR : TellsApart c R R')
    (h : EffI (Γ.sub R) (fun p => ex p.1) (fun p => ans p.1) fun p => t p.1)
    (h' : EffI (Γ.sub R') (fun p => ex p.1) (fun p => ans p.1) fun p => t p.1) : EffI Γ ex ans t := by
  obtain ⟨u, runs, near⟩ := h.prec (Δ := Γ.prec.sub fun p => R p.1)
    (Ctx.Le.refl.ext.sub.toSub fun p => p.2) polyU_prec.weakenSub
  obtain ⟨v, runs', near'⟩ := h'.prec (Δ := Γ.prec.sub fun p => R' p.1)
    (Ctx.Le.refl.ext.sub.toSub fun p => p.2) polyU_prec.weakenSub
  obtain ⟨w, runs, chosen⟩ := Runs.glue (Γ := Γ.prec) (β := fun p => β p.1) (ans := fun p => ans p.1) hc.weaken
    (fun p => hR p.1) runs runs'
  exact ⟨w, runs, fun p => (chosen p).elim (fun ⟨r, e⟩ => e ▸ near ⟨p, r⟩) fun ⟨r, e⟩ => e ▸ near' ⟨p, r⟩⟩

local_rules EffI

/-- The loop, with an invariant under which the states are small. -/
theorem iter' {f : ∀ i, ℕ → σ i → Process (S i) (σ i)} {s : ∀ i, σ i} {n : Γ.ι → ℕ} (I : ∀ i, ℕ → σ i → Prop)
    (hn : PolyU Γ n) (hs : Poly Γ s) (h₀ : ∀ i, I i 0 (s i))
    (hI : ∀ i j x, j < n i → I i j x → ∀ y, (f i j x).CanReturn (ans i) y → I i (j + 1) y)
    (small : Small Γ σ fun i x => ∃ j ≤ n i, I i j x)
    (hf : EffI (Γ.ext (fun i => UnaryNumber × σ i) fun i p => p.1.n < n i ∧ I i p.1.n p.2) (fun p => ex p.1)
      (fun p => ans p.1)
      fun p => f p.1 p.2.1.1.n p.2.1.2) : EffI Γ ex ans fun i => Process.iter (f i) (s i) (n i) := by
  obtain ⟨g, runs, near⟩ := prec_ext (k := fun i (x : UnaryNumber × σ i) => f i x.1.n x.2) hf Ctx.Le.refl.ext
    (polyU_prec.un_add hn.toPoly.un_size.weaken)
  have near' (p : Γ.prec.ι) j x (hj : j < n p.1) (hx : I p.1 j x) := near p (⟨j⟩, x) ⟨hj, hx⟩
  refine ⟨fun p => Process.iter (fun j x => g p (⟨j⟩, x)) (s p.1) (n p.1), ?_,
    fun p => (Near.iter (I p.1) (h₀ _) (hI _) (near' p)).mono (err_add _ _ le_rfl)⟩
  exact .iter (fun p => I p.1) hn.weaken hs.weaken (fun p => h₀ _)
    (fun p j x hj hx y o => hI _ j x hj hx y ((near' p j x hj hx).out _ o)) small.weaken runs

@[poly] theorem iter {f : ∀ i, ℕ → σ i → Process (S i) (σ i)} {s : ∀ i, σ i} {n : Γ.ι → ℕ} (hn : PolyU Γ n)
    (hs : Poly Γ s)
    (hf : EffI (Γ.ext (fun i => UnaryNumber × σ i) fun i p =>
      p.1.n < n i ∧ (Process.iter (f i) (s i) p.1.n).CanReturn (ans i) p.2) (fun p => ex p.1) (fun p => ans p.1)
        fun p =>
        f p.1 p.2.1.1.n p.2.1.2)
    (small : Small Γ σ fun i x => ∃ j ≤ n i, (Process.iter (f i) (s i) j).CanReturn (ans i) x) :
    EffI Γ ex ans fun i => Process.iter (f i) (s i) (n i) :=
  iter' _ hn hs (fun _ => rfl) (fun _ _ _ _ h _ h' => out_bind.2 ⟨_, h, h'⟩) small hf

theorem foldlM' {l : ∀ i, List (α i)} {f : ∀ i, σ i → α i → Process (S i) (σ i)} {s : ∀ i, σ i}
    (I : ∀ i, List (α i) → σ i → Prop) (hl : Poly Γ l) (hs : Poly Γ s) (h₀ : ∀ i, I i [] (s i))
    (hI : ∀ i u a v x, l i = u ++ a :: v → I i u x → ∀ y, (f i x a).CanReturn (ans i) y → I i (u ++ [a]) y)
    (small : Small Γ σ fun i x => ∃ u v, l i = u ++ v ∧ I i u x)
    (hf : EffI (Γ.ext (fun i => σ i × α i) fun i p => ∃ u v, l i = u ++ p.2 :: v ∧ I i u p.1) (fun p => ex p.1)
      (fun p => ans p.1) fun p => f p.1 p.2.1.1 p.2.1.2) : EffI Γ ex ans fun i => (l i).foldlM (f i) (s i) := by
  obtain ⟨g, runs, near⟩ := prec_ext (k := fun i (x : σ i × α i) => f i x.1 x.2) hf Ctx.Le.refl.ext
    (polyU_prec.un_add hl.un_length.toPoly.un_size.weaken)
  have near' (p : Γ.prec.ι) u a v x (e : l p.1 = u ++ a :: v) (hx : I p.1 u x) := near p (x, a) ⟨u, v, e, hx⟩
  refine ⟨fun p => (l p.1).foldlM (fun x a => g p (x, a)) (s p.1), ?_,
    fun p => (Near.foldlM (I p.1) (h₀ _) (hI _) (near' p)).mono (err_add _ _ le_rfl)⟩
  have swapped : (Γ.prec.ext (fun p => α p.1 × σ p.1) fun p x => ∃ u v, l p.1 = u ++ x.1 :: v ∧ I p.1 u x.2).Le
      (Γ.prec.ext (fun p => σ p.1 × α p.1) fun p x => ∃ u v, l p.1 = u ++ x.2 :: v ∧ I p.1 u x.1)
      fun p => ⟨p.1, (p.2.1.2, p.2.1.1), p.2.2⟩ := Ctx.Le.refl.ext.cut (Poly.var.snd.mk Poly.var.fst) _
  exact .foldlM (fun p => I p.1) hl.weaken hs.weaken (fun p => h₀ _)
    (fun p u a v x e hx y o => hI _ u a v x e hx y ((near' p u a v x e hx).out _ o)) small.weaken
    (runs.le swapped)

@[poly] theorem mapM {l : ∀ i, List (α i)} {f : ∀ i, α i → Process (S i) (β i)} (hl : Poly Γ l)
    (hf : EffI (Γ.ext α fun i x => x ∈ l i) (fun p => ex p.1) (fun p => ans p.1) fun p => f p.1 p.2.1) :
    EffI Γ ex ans fun i => (l i).mapM (f i) := by
  have digits := hl.un_length.toPoly.un_size
  obtain ⟨g, runs, near⟩ := hf.prec_ext Ctx.Le.refl.ext (polyU_prec.un_add digits.weaken)
  exact ⟨fun p => (l p.1).mapM (g p), .mapM hl.weaken runs,
    fun p => (Near.mapM (near p)).mono (err_add _ _ le_rfl)⟩

open Classical in
/-- The same outputs, read as objects of another type. -/
theorem of_map {G : ∀ i, β i → α i}
    (h : EffI Γ ex ans fun i => (t i).bind fun b => .ret (G i b)) (inj : ∀ i, (G i).Injective)
    (e : ∀ i b, enc (G i b) = enc b) : EffI Γ ex ans t := by
  let back i (a : α i) : Process (S i) (β i) := if h : ∃ b, G i b = a then .ret h.choose else t i
  have undo i b : back i (G i b) = .ret b := by
    have found : ∃ b', G i b' = G i b := ⟨b, rfl⟩
    simp only [back, found, dite_true, inj i found.choose_spec]
  have source (p : (Γ.ext α fun i => ((t i).bind fun b => .ret (G i b)).CanReturn (ans i)).ι) : ∃ b, p.2.1 = G p.1 b :=
    (out_bind.1 p.2.2).imp fun _ h => h.2
  choose b hb using source
  refine (h.bind (k := back) ((ret (a := b) (Poly.var.of_enc fun p => ?_)).congr fun p => ?_)).congr fun i => ?_
  · rw [hb, e]
  · rw [hb, undo]
  · simp [undo]

@[poly] theorem pi {J : Γ.ι → Type} [∀ i, DecidableEq (J i)] [∀ i, Enumeration (J i)] [∀ i, Enc (J i)]
    {β : ∀ i, J i → Type} [∀ i j, Enc (β i j)] {f : ∀ i j, Process (S i) (β i j)} (hJ : PolyEnum Γ J)
    (h : EffI (Γ.ext J fun _ _ => True) (fun p => ex p.1) (fun p => ans p.1) fun p => f p.1 p.2.1) :
    EffI Γ ex ans fun i => Process.pi (f i) := by
  have table := mapM (f := fun i j => (f i j).bind fun a => .ret (⟨j, a⟩ : Σ j, β i j)) hJ
    ((h.le Ctx.Le.refl.all).bind (by poly))
  refine of_map (G := fun i x => Enumeration.list.map fun j => (⟨j, x j⟩ : Σ j, β i j))
    (table.congr fun _ => (pi_bind_list ..).symm) (fun _ _ _ e => funext fun j => ?_) fun _ _ => rfl
  exact eq_of_heq (Sigma.mk.inj (List.map_inj_left.1 e j (Enumeration.complete j))).2

@[poly] theorem ask {q : ∀ i, (S i).Query} {k : ∀ i, (S i).Answer (q i) → Process (S i) (β i)}
    (h : PolyT Γ fun i => InterfaceCode.q (q i))
    (hk : EffI (Γ.ext (fun i => (S i).Answer (q i)) fun i => ans i (q i)) (fun p => ex p.1) (fun p => ans p.1) fun p =>
      k p.1 p.2.1) (hs : Small Γ (fun i => (S i).Answer (q i)) fun i => ans i (q i)) :
      EffI Γ ex ans fun i => .ask (q i) (k i) :=
  bind (query h hs) (hk.le (Ctx.Le.refl.ext.cut .var fun p => out_query.1 p.2.2))

/-- A party with the first of two interfaces. -/
theorem inl {ans : ∀ i, AllowedAnswers (S i ⊞ S' i)}
    (ht : EffI Γ ex (fun i q => ans i (.inl q)) t) :
    EffI Γ ex ans fun i => (t i).subst fun q => .query (S := S i ⊞ S' i) (.inl q) :=
  have ⟨_, runs, near⟩ := ht
  ⟨_, runs.inl, fun p => (near p).subst_same fun _ _ => out_query.1⟩

end EffI

end QL
