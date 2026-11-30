/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Uniform.Template.Flat
import QL.Quantum.Listing.Units.Templates
import QL.Quantum.Listing.Written.Gates
public import QL.Quantum.Texts.Gates.Worded
public import QL.Close.Long.Hosted
import Batteries.Data.BitVec.Lemmas
public import QL.Quantum.Listing.Once.Run
import QL.Quantum.Stages.Rules.Mat
public import QL.Quantum.Stages.Rules.Along
import QL.Quantum.Uniform.Staged.QForms

/-! # Templates that apply a staged circuit to a register are written out -/

public section

namespace QL

open QL.BinaryTree Staged Function Hole Common

/-! ## A circuit beside an idle register -/

/-- The first register, and the two others as its control. -/
@[expose] def Staged.split (A K H : Type) : (A × K) × H ≃ Σ _ : K × H, A :=
  ⟨fun p => ⟨(p.1.2, p.2), p.1.1⟩, fun p => ((p.2, p.1.1), p.1.2), fun _ => rfl, fun _ => rfl⟩

/-- `E` on the first register; the second one and `H` are idle. -/
@[expose] noncomputable def Staged.aside {A B K H : Type} (E : Staged A B) : Staged ((A × K) × H) ((B × K) × H) :=
  map (split A K H) ⨾ ctl (fun _ => E) ⨾ map (split B K H).symm

/-- An idle register is a control. -/
private theorem Compiles.of_beside {G Λ ι Θ X : Type} {O : Acts G Λ ι} [O.Plain] {A B H : X → Type}
    {E : ∀ x, Staged (A x) (B x)} {l lay lay'}
    (h : Compiles (O.hardware Θ False) l (fun x => beside (H := H x) (E x)) lay lay') :
    Compiles (O.hardware Θ False) l (fun y : Σ x, H x => E y.1) (fun u => lay ⟨u.1.1, u.2, u.1.2⟩)
      fun u => lay' ⟨u.1.1, u.2, u.1.2⟩ := by
  classical
  obtain ⟨_, _, _, rfl, first, rest⟩ := h.of_seq fun _ => rfl
  obtain ⟨_, _, _, rfl, middle, last⟩ := rest.of_seq fun _ => rfl
  have renamed {S : X → Type} {T T' : X → Type} {f : ∀ x, T x → T' x} {l lay lay'}
      (h : Compiles (O.hardware Θ False) l (fun x => .map (f x)) lay lay') {e : ∀ y : Σ x, H x, S y.1 → T y.1}
      (inj : Injective (Sigma.map Sigma.fst fun y u => f _ (e y u))) : (O.hardware Θ False).applies l (fun _ => 1)
        (fun u => lay (u.map Sigma.fst e)) fun u => lay' (u.map Sigma.fst fun y u => f _ (e y u)) :=
    ⟨(Acts.fuse_forward h).strictly.narrow inj
      (fun x _ _ => by simp [Staged.map, Matrix.one_apply, (inj.of_sigma_map x).eq_iff])
      fun _ u _ off => ite_eq_right fun same => off ⟨u, same.symm⟩, nofun⟩
  exact .before (renamed first (e := fun y u => (u, y.2)) (by rintro ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ ⟨⟩; rfl))
    (.after (Acts.of_ctl middle rfl rfl (fun _ => .rfl) .rfl .rfl)
      (renamed last (e := fun y u => ⟨y.2, u⟩) (by rintro ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ ⟨⟩; rfl)))

/-- Two idle registers are one control. -/
private theorem Compiles.aside {G Λ ι Θ X : Type} {O : Acts G Λ ι} [O.Plain] {A B K H : X → Type}
    {E : ∀ x, Staged (A x) (B x)} {l lay lay'}
    (h : Compiles (O.hardware Θ False) l (fun x => beside (H := H x) (beside (H := K x) (E x))) lay lay') :
    Compiles (O.hardware Θ False) l (fun x => .ctl fun _ : K x × H x => E x)
      (fun u => lay ⟨u.1, (Staged.split ..).symm u.2⟩)
      fun u => lay' ⟨u.1, (Staged.split ..).symm u.2⟩ :=
  .ctl (h.of_beside.of_beside.pull (φ := fun y : Σ x, K x × H x => ⟨⟨y.1, y.2.2⟩, y.2.1⟩)
    (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨⟩; rfl))

private theorem eq_of_padTo_prefixCode {b : ℕ} {v v' : BinaryTree} (short : v.prefixCode.length ≤ b)
    (short' : v'.prefixCode.length ≤ b) (same : padTo b v.prefixCode = padTo b v'.prefixCode) : v = v' := by
  have width {v : BinaryTree} (short : v.prefixCode.length ≤ b) : parse (.ofFn (padTo b v.prefixCode)) = v :=
    parse_ofFn ((length_prefixCode v).ge.trans (Nat.succ_le_succ short))
  rw [← width short, same, width short']

section
variable [Phase] {Q : QCtx} {a o r : Q.par.ι → ℕ} {tight : Tally}
  {A B K : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)] [∀ j, Enc (K j)]

/-- A circuit without calls, beside an idle register. -/
theorem HStg.aside [HMode] [Among] [Extra] [Extra.Hosted] {E : ∀ j, Staged (A j) (B j)} (h : QStg Q False ⊤ ⊤ E)
    (hK : Q.Occ K ⊤) (hr : PolyU Q.par r := by exact .const _) : HStg Q False a o (fun _ => 1) (fun _ => 0) r
      (.when (A := fun j => A j × K j) ⊤) (.when (A := fun j => B j × K j) ⊤) (fun _ j => aside (E j)) tight :=
  have twice : HStg Q False a o _ _ r (.when ⊤) (.when ⊤) _ tight :=
    .small ((h.first hK).iff (by simp) (by simp)) hr _
  ⟨twice.ok, twice.src, twice.tgt, hr, twice.built.imp (fun _ => id) fun _ 𝓑 _ _ built =>
    .renamed (fun _ => Staged.split ..) (fun _ => (Staged.split ..).symm) (twice.src.apart 𝓑).templates.part
      (twice.tgt.apart 𝓑).templates.part fun X Θ ψ τ inj => (built X Θ ψ τ inj).aside⟩

/-! ## The template as a unit -/

section
variable {a' b n : ℕ} {c : BinaryTree} {f : ℕ}

/-- The gate that computes the content of the further wires from the input and the register. -/
private def gateLoad (a' b n : ℕ) (c : BinaryTree) (f : ℕ) : Gate (Fin a' ⊕ Fin b ⊕ Fin n) :=
  .xor c f ((List.finRange a').map .inl ++ (List.finRange b).map fun k => .inr (.inl k))
    ((List.finRange n).map fun k => .inr (.inr k))

private theorem wf_load : (gateLoad a' b n c f).WF :=
  ⟨(List.nodup_finRange _).map (Sum.inr_injective.comp Sum.inr_injective), by simp [List.disjoint_left]⟩

/-- `L` moves the bits `y` of the register to the further wires, which then hold `s`; its reverse moves them back. -/
private structure Loads (L : Circ (Fin a' ⊕ Fin b ⊕ Fin n)) (x : Fin a' → Bool) (y : Fin b → Bool)
    (s : Fin n → Bool) : Prop where
  forth : L.act (.ket (Sum.elim x (Sum.elim y fun _ => false))) = .ket (Sum.elim x (Sum.elim (fun _ => false) s))
  back : Circ.act L.reverse (.ket (Sum.elim x (Sum.elim (fun _ => false) s))) =
    .ket (Sum.elim x (Sum.elim y fun _ => false))

private theorem loads_gateLoad [Among] {c' f'} {x : Fin a' → Bool} {y : Fin b → Bool} {s : Fin n → Bool}
    (load : answer c f (.ofFn x ++ .ofFn y) = .ofFn s) (out : answer c' f' (.ofFn s) = .ofFn y) :
    Loads [gateLoad a' b n c f, gateOut a' b n c' f'] x y s := by
  have loaded : Gate.flip c f ((List.finRange a').map .inl ++ (List.finRange b).map fun k => .inr (.inl k))
      ((List.finRange n).map fun k => .inr (.inr k)) (Sum.elim x (Sum.elim y fun _ => false)) =
      (Sum.elim x (Sum.elim y s) : Fin a' ⊕ Fin b ⊕ Fin n → Bool) :=
    (flip_second (by simpa [List.ofFn_eq_map, comp_def] using load)).trans (by simp)
  have read := flip_out (x := x) out
  constructor
  · simp only [Circ.act_cons, Circ.act_nil, gateLoad, gateOut]
    rw [Gate.act_xor_ket wf_load, loaded, Gate.act_xor_ket wf_out, ← read, Gate.flip_flip wf_out]
  · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, Circ.act_cons, Circ.act_nil,
      gateLoad, gateOut]
    rw [Gate.act_xor_ket wf_out, read, Gate.act_xor_ket wf_load, ← loaded, Gate.flip_flip wf_load]

/-- What `D` carries out on the further wires is carried out on the register, between `L` and its reverse. -/
private theorem Plug.Carries.loaded {𝓑 : Plug} {a o r : ℕ} {X : Type} {A : X → Type}
    {C : ∀ k, Staged (A k × 𝓑.Regs r) (A k × 𝓑.Regs r)} {D : HCirc (Fin a' ⊕ Fin b ⊕ Fin n) (Fin r)}
    {L : Circ (Fin a' ⊕ Fin b ⊕ Fin n)} (wf : L.WF) (wf' : Circ.WF L.reverse) {x : X → Fin a' → Bool}
    {y : ∀ k, A k → Fin b → Bool} {s : ∀ k, A k → Fin n → Bool} (hx : x.Injective) (hy : ∀ k, (y k).Injective)
    (loads : ∀ k u, Loads L (x k) (y k u) (s k u)) :
    let inside (p : Σ k, A k × 𝓑.Regs r) :=
      some ((), Sum.elim (x p.1) (Sum.elim (fun _ => false) (s p.1 p.2.1)), 𝓑.emb ∘ p.2.2)
    let outside (p : Σ k, A k × 𝓑.Regs r) :=
      some ((), Sum.elim (x p.1) (Sum.elim (y p.1 p.2.1) fun _ => false), 𝓑.emb ∘ p.2.2)
    𝓑.Carries (Θ := Unit) a o False D C inside inside →
      𝓑.Carries (Θ := Unit) a o False (.small L ++ D ++ .small L.reverse) C outside outside := by
  intro inside outside h
  have apart {p q z} (hp : z ∈ outside p) (hq : z ∈ outside q) : p = q := by
    obtain ⟨k, u, g⟩ := p
    obtain ⟨k', u', g'⟩ := q
    obtain ⟨-, wires, regs⟩ : _ ∧ _ ∧ _ := by
      simpa only [outside, Option.some.injEq, Prod.mk.injEq] using hp.trans hq.symm
    obtain rfl : k = k' := hx (funext fun j => congrFun wires (.inl j))
    obtain rfl : u = u' := hy k (funext fun j => congrFun wires (.inr (.inl j)))
    rw [show g = g' from 𝓑.emb.injective.comp_left regs]
  rw [Plug.Carries, Plug.list_append, Plug.list_append]
  refine (Compiles.before (Plug.applies_small wf (fun _ _ _ => by simp [Matrix.one_apply])
    (Compiles.fuse Plug.run_adj_adj h).1.apart nofun ?_) h).after (Plug.applies_small wf'
      (fun _ _ _ => by simp [Matrix.one_apply]) (fun _ _ _ => apart) nofun ?_)
  · rintro p _ ⟨⟩
    exact ⟨_, rfl, (loads p.1 p.2.1).forth⟩
  · rintro p _ ⟨⟩
    exact ⟨_, rfl, (loads p.1 p.2.1).back⟩

omit [Phase] in
/-- The template acts on the further wires, while the input wires hold `x k`. -/
private theorem Plug.Carries.further {𝓑 : Plug} {a o r : ℕ} {X : Type} {A B : X → Type}
    {C : ∀ k, Staged (A k × 𝓑.Regs r) (B k × 𝓑.Regs r)} {D : HCirc (Fin n) (Fin r)} {x : X → Fin a' → Bool}
    (hx : x.Injective) {α : ∀ k, A k → Option BinaryTree} {β : ∀ k, B k → Option BinaryTree}
    {t : X → BinaryTree → Fin n → Bool} (h : ∀ (Θ : Type) (θ : X → Θ), θ.Injective → 𝓑.Carries a o False D C
      (fun p => (α _ p.2.1).map fun v => (θ p.1, t p.1 v, fun k => 𝓑.put p.2.2 (fun _ => 𝓑.zero) ⟨k⟩))
      fun p => (β _ p.2.1).map fun v => (θ p.1, t p.1 v, fun k => 𝓑.put p.2.2 (fun _ => 𝓑.zero) ⟨k⟩)) :
    𝓑.Carries (Θ := Unit) (ι := Fin a' ⊕ Fin b ⊕ Fin n) a o False (D.on (fun k => .inr (.inr k)) id) C
      (fun p => (α _ p.2.1).map fun v => ((), Sum.elim (x p.1) (Sum.elim (fun _ => false) (t p.1 v)), 𝓑.emb ∘ p.2.2))
      fun p => (β _ p.2.1).map fun v =>
        ((), Sum.elim (x p.1) (Sum.elim (fun _ => false) (t p.1 v)), 𝓑.emb ∘ p.2.2) := by
  let e (k : Fin n) : Fin a' ⊕ Fin b ⊕ Fin n := .inr (.inr k)
  let rest (k : X) : 𝓑.Rest e (id : Fin r → _) Unit :=
    ((), Sum.elim (x k) (fun _ => false) ∘ Subtype.val, fun k => (k.2 ⟨k.1, rfl⟩).elim)
  have inner := h _ rest fun k k' same => hx (funext fun j => congrFun (congrArg (·.2.1) same) ⟨.inl j, nofun⟩)
  have seen (k : X) (u : Fin n → Bool) (g : Fin r → 𝓑.W) :
      Plug.inside e id ((), Sum.elim (x k) (Sum.elim (fun _ => false) u), g) = (rest k, u, g) := by
    refine Prod.ext (Prod.ext rfl (Prod.ext (funext ?_) (funext fun k => (k.2 ⟨k.1, rfl⟩).elim))) rfl
    rintro ⟨_ | _ | k, off⟩
    exacts [rfl, rfl, (off ⟨k, rfl⟩).elim]
  refine .on (e := e) (Sum.inr_injective.comp Sum.inr_injective) Lined.keeps_work injective_id ?_
  simpa only [Plug.put_slot, Option.map_map, comp_def, seen] using inner

end

/-- The template on the further wires, between the gates `L`, which do not change the input, and their reverse. -/
private theorem HFlat.between [HMode] {Γ : Ctx} {a o N c r n a' b : Γ.ι → ℕ} {D : ∀ i, HCirc (Fin (n i)) (Fin (r i))}
    (hD : HFlat Γ a o N c r n D) (ha' : PolyU Γ a') (hb : PolyU Γ b)
    {L : ∀ i, Circ (Fin (a' i) ⊕ Fin (b i) ⊕ Fin (n i))} (hL : Poly Γ L)
    (G : Type) [Gates G] [Spelling G] [Enc G] [Spelling.Polys G]
    (first : ∀ i, (L i).WF ∧ (HCirc.small (L i) : HCirc _ (Fin (r i))).Reads (·.isLeft))
    (last : ∀ i, Circ.WF (L i).reverse ∧ (HCirc.small (L i).reverse : HCirc _ (Fin (r i))).Reads (·.isLeft)) :
    let E i := HCirc.small (L i) ++ (D i).on (fun k => .inr (.inr k)) id ++ .small (L i).reverse
    (Poly Γ fun i => (HUnit.mk (n i) _ (E i)).template G) ∧
      (Γ.Bdd fun i m => (HUnit.mk (n i) _ (E i)).cost ≤ (N i + 1) * m) ∧
      ∀ i, (HUnit.mk (n i) _ (E i)).WF (a i) (o i) := by
  intro E
  obtain ⟨m, hm, cost⟩ := hD.cost
  have job : Poly Γ fun i => HJob.mk _ _ (D i) := (hD.wires.mk (hD.regs.mk hD.poly)).of_enc fun _ => rfl
  have middle : Poly Γ fun i => (D i).on (fun k => (.inr (.inr k) : Fin (a' i) ⊕ Fin (b i) ⊕ Fin (n i))) id :=
    job.hjob_gates.hcirc_on Poly.var.inr.inr .var
  have whole : Poly Γ E := hL.share fun loader =>
    (loader.hcirc_small.list_append middle.weaken).list_append loader.list_reverse.hcirc_small
  have template : Poly Γ fun i => (HUnit.mk (n i) _ (E i)).template G := whole.once fun gates =>
    (Poly.hunit_mk ha'.weaken hb.weaken hD.wires.weaken hD.regs.weaken gates).template_of_gates gates
  refine ⟨template,
    ⟨_, (((((ha'.bd.add hb.bd).add hD.wires.bd).add hD.regs.bd).add (hL.cost_small (ρ := fun i => Fin (r i)))).add
      (hL.list_reverse.cost_small (ρ := fun i => Fin (r i)))).add hm, fun i => ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · have := cost i
    simp only [E, HUnit.cost, HCirc.cost_append, HCirc.cost_on, mul_add, add_mul, one_mul] at this ⊢
    omega
  · exact HCirc.all_append.2 ⟨HCirc.all_append.2 ⟨HCirc.WF.small (first i).1,
      (hD.wf i).on (Sum.inr_injective.comp Sum.inr_injective) injective_id⟩, HCirc.WF.small (last i).1⟩
  · exact HCirc.all_append.2 ⟨HCirc.all_append.2 ⟨(first i).2,
      HCirc.Reads.on (S := fun _ => False) (fun _ _ _ _ _ _ h => h) _ nofun⟩, (last i).2⟩

/-- Strings for the contents of a register, which are written and read in polynomial time; zeros may follow. A string
is at most `k i` bits longer than the code of the content. -/
structure Spelt (Γ : Ctx) {X : Γ.ι → Type} {A : ∀ i, X i → Type} [∀ i x, Enc (A i x)]
    (spell : ∀ i x, A i x → List Bool) (k : Γ.ι → ℕ) : Prop where
  extra : PolyU Γ k
  short i x u : (spell i x u).length ≤ k i + (bitsOf u).length
  inj i x u u' n n' : spell i x u ++ .replicate n false = spell i x u' ++ .replicate n' false → u = u'
  write {Δ : Ctx} {φ} (le : Δ.Le Γ φ) {x : ∀ j, X (φ j)} {u : ∀ j, A _ (x j)} :
    Poly Δ u → Poly Δ fun j => spell _ _ (u j)
  read {Δ : Ctx} {φ} (le : Δ.Le Γ φ) {x : ∀ j, X (φ j)} {u : ∀ j, A _ (x j)} {n : Δ.ι → ℕ} :
    (Poly Δ fun j => spell _ _ (u j) ++ .replicate (n j) false) → Poly Δ u

variable {Γ : Ctx} {X : Γ.ι → Type} [∀ i, Enc (X i)] {A : ∀ i, X i → Type} [∀ i x, Enc (A i x)]
  {spell : ∀ i x, A i x → List Bool} {k : Γ.ι → ℕ}

/-- Uniform gates that write the input `x` and the content `u` of the register onto the grid `G i`. -/
private theorem exists_loader [Among] (hΓ : (QCtx.of Γ).Ok) (spelt : Spelt Γ spell k)
    {G : Γ.ι → UnaryNumber × UnaryNumber} (hG : Poly Γ G) (hn : PolyU Γ fun i => area (G i)) (two : ∀ i, 2 ≤ rows (G i))
    (fit : ∀ i x (u : A i x), 2 * ((Γ.inp i ⫶ enc x) ⫶ enc u).size ≤ (G i).2.n) :
    let b i := (G i).2.n + k i
    (∀ i x (u : A i x), (bitsOf x).length ≤ b i ∧ (spell i x u).length ≤ b i) ∧
    ∃ L : ∀ i, Circ (Fin (b i) ⊕ Fin (b i) ⊕ Fin (area (G i))), Poly Γ L ∧ ∀ i, (L i).WF ∧
      Circ.WF (L i).reverse ∧ (∀ ρ : Type, (HCirc.small (L i) : HCirc _ ρ).Reads (·.isLeft) ∧
        (HCirc.small (L i).reverse : HCirc _ ρ).Reads (·.isLeft)) ∧
      ∀ x u, Loads (L i) (padTo _ (bitsOf x)) (padTo _ (spell i x u)) (seed (G i) ((Γ.inp i ⫶ enc x) ⫶ enc u)) := by
  intro b
  have fits i x (u : A i x) : (bitsOf x).length ≤ b i ∧ (spell i x u).length ≤ b i := by
    have := fit i x u
    have := length_prefixCode (enc x)
    have := length_prefixCode (enc u)
    have := spelt.short i x u
    simp only [size_cons, bitsOf, b] at *
    omega
  have width : PolyU Γ fun i => (G i).2.n := hG.snd.un_n
  have hb : PolyU Γ b := width.un_add spelt.extra
  have inp : Poly Γ Γ.inp := ⟨.inp, hΓ.inp⟩
  obtain ⟨c₁, f₁, hc₁, hf₁, e₁⟩ := exists_code hΓ.unary hΓ.inp (T := fun i => Σ x, A i x)
    (x := fun i p => .ofFn (padTo (b i) (bitsOf p.1)) ++ .ofFn (padTo (b i) (spell i p.1 p.2)))
    (y := fun i p => .ofFn (seed (G i) ((Γ.inp i ⫶ enc p.1) ⫶ enc p.2))) (hb.bd.add hb.bd) (by simp) fun le hx => by
      have input := (Poly.list_take_un (hb.le le) hx).val_parse.congr fun j => by
        rw [List.take_left' List.length_ofFn, ofFn_padTo (fits _ _ j.2.2).1, bitsOf, parse_prefixCode_append]
      have content := spelt.read le ((Poly.list_drop_un (hb.le le) hx).congr fun j => by
        rw [List.drop_left' List.length_ofFn, ofFn_padTo (fits ..).2])
      exact (hG.le le).hole_seed_list (PolyT.cons (PolyT.cons (inp.le le) input) content)
  obtain ⟨c₂, f₂, hc₂, hf₂, e₂⟩ := exists_code hΓ.unary hΓ.inp (T := fun i => Σ x, A i x)
    (x := fun i p => .ofFn (seed (G i) ((Γ.inp i ⫶ enc p.1) ⫶ enc p.2)))
    (y := fun i p => .ofFn (padTo (b i) (spell i p.1 p.2))) hn.bd (by simp) fun le hx => by
      have content : Poly _ fun j : Σ i, Σ x, A i x => j.2.2 :=
        (Poly.list_drop_un (width.le le) hx).val_parse.val_tl.of_enc fun j => by
        have read := parse_eq_of_prefix (prefixCode_prefix_grid (B := G j.1) (t := 1) (T := tapes [nil, _]) (two j.1)
          (fit _ _ j.2.2))
        rw [mul_one] at read
        exact congrArg BinaryTree.tl read
      exact .list_pad (hb.le le) (spelt.write le content) (.const false)
  have input := (Poly.list_finRange hb).list_map
    (f := fun i k => (.inl k : Fin (b i) ⊕ Fin (b i) ⊕ Fin (area (G i)))) Poly.var.inl
  have output := (Poly.list_finRange hb).list_map
    (f := fun i k => (.inr (.inl k) : Fin (b i) ⊕ Fin (b i) ⊕ Fin (area (G i)))) Poly.var.inl.inr
  have work := (Poly.list_finRange hn).list_map
    (f := fun i k => (.inr (.inr k) : Fin (b i) ⊕ Fin (b i) ⊕ Fin (area (G i)))) Poly.var.inr.inr
  refine ⟨fits,
    fun i => [gateLoad (b i) (b i) (area (G i)) (c₁ i) (f₁ i), gateOut (b i) (b i) (area (G i)) (c₂ i) (f₂ i)],
    (Poly.gate_xor hc₁ hf₁ (input.list_append output) work).cons ((Poly.gate_xor hc₂ hf₂ work output).cons .nil),
    fun i => ⟨?_, ?_, fun _ => ?_, fun x u => loads_gateLoad (e₁ i ⟨x, u⟩) (e₂ i ⟨x, u⟩)⟩⟩
  · simp [Circ.wf_cons, wf_load, wf_out, Circ.wf_nil]
  · simp [Circ.wf_cons, wf_load, wf_out, Circ.wf_nil]
  · simp [HCirc.Reads, HCirc.small, gateLoad, gateOut, HGate.targets]

/-- The input `x` stands on the input wires, the basis state on the output wires, and the further wires are blank. -/
theorem HStg.unit [HMode] [Among] {a o N c r : Γ.ι → ℕ} [∀ i, Enc.Injective (X i)] [∀ i x, Nonempty (A i x)]
    {C : ∀ (𝓑 : Plug) i x, Staged (A i x × 𝓑.Regs (r i)) (A i x × 𝓑.Regs (r i))}
    (h : HStg ((QCtx.of Γ).reg X) False a o N c r (.when (A := fun j => A j.1 j.2.1) ⊤)
      (.when (A := fun j => A j.1 j.2.1) ⊤) (fun 𝓑 j => C 𝓑 j.1 j.2.1) tight) (hΓ : (QCtx.of Γ).Ok)
    (spelt : Spelt Γ spell k) (G₀ : Type) [Gates G₀] [Spelling G₀] [Enc G₀] [Spelling.Polys G₀] :
    ∃ (b w : Γ.ι → ℕ) (D : ∀ i, HCirc (Fin (b i) ⊕ Fin (b i) ⊕ Fin (w i)) (Fin (r i))),
      (Poly Γ fun i => (b i, (HUnit.mk (w i) _ (D i)).template G₀)) ∧
      (Γ.Bdd fun i m => (HUnit.mk (w i) _ (D i)).cost ≤ (N i + 1) * m) ∧
      ∀ i, (HUnit.mk (w i) _ (D i)).WF (a i) (o i) ∧ (c i, (D i).tally lastRegister) ∈ tight ∧
        (∀ x (u : A i x), (bitsOf x).length ≤ b i ∧ (spell i x u).length ≤ b i) ∧
        ∀ 𝓑 : Plug, 𝓑.Good (a i) (o i) →
          let place (p : Σ x, A i x × 𝓑.Regs (r i)) := some ((), Sum.elim (padTo _ (bitsOf p.1))
            (Sum.elim (padTo _ (spell i p.1 p.2.1)) fun _ => false), 𝓑.emb ∘ p.2.2)
          𝓑.Carries (Θ := Unit) (a i) (o i) False (D i) (C 𝓑 i) place place := by
  obtain ⟨G, D, hG, hD, counted, rows, room, run⟩ := h.flat
  obtain ⟨fits, first, gates, loader⟩ := exists_loader hΓ spelt hG hD.wires rows fun i x u =>
    room (.single .empty) ⟨i, x, trivial⟩ _ (.inl ⟨u, Codes.when_eq_some.2 ⟨trivial, rfl⟩⟩)
  let b i := (G i).2.n + k i
  have hb : PolyU Γ b := hG.snd.un_n.un_add spelt.extra
  choose wf wf' reads loads using loader
  obtain ⟨poly, cost, unit⟩ := hD.between hb hb gates G₀ (fun i => ⟨wf i, (reads i _).1⟩)
    fun i => ⟨wf' i, (reads i _).2⟩
  refine ⟨b, _, _, hb.toPoly.mk poly, cost, fun i => ⟨unit i, by simpa using counted i, fits i, fun 𝓑 good => ?_⟩⟩
  have input : Injective fun x : X i => padTo (b i) (bitsOf x) := fun x x' same => Enc.Injective.inj
    (eq_of_padTo_prefixCode (fits i x (Classical.arbitrary _)).1 (fits i x' (Classical.arbitrary _)).1 same)
  have register x : Injective fun u : A i x => padTo (b i) (spell i x u) := fun u u' same =>
    spelt.inj i x u u' _ _ ((ofFn_padTo (fits i x u).2).symm.trans
      ((congrArg List.ofFn same).trans (ofFn_padTo (fits i x u').2)))
  have inner := Plug.Carries.further (b := b i) (C := C 𝓑 i) input (α := fun _ u => some (enc u))
    (β := fun _ u => some (enc u)) (t := fun x v => seed (G i) ((Γ.inp i ⫶ enc x) ⫶ v)) fun Θ θ inj => by
      simpa only [Codes.when, Pi.top_apply, Prop.top_eq_true, ite_true] using
        run 𝓑 i good (X i) Θ (fun x => ⟨i, x, trivial⟩) θ (fun _ => rfl) inj
  exact Plug.Carries.loaded (wf i) (wf' i) input register (loads i) inner

end

/-! ## The trusted template -/

/-- The basis states have other names. -/
theorem Common.Template.Applies.along {G G' X : Type} [Gates G] [Gates G'] [Gates.Matrices G] [Gates.Matrices G']
    {𝒞 : Common.QuantumCircuit G} {T : Template G'} {a : ℕ} {input : X → List Bool} {S₀ S : X → Type}
    {U₀ : ∀ x, Staged (S₀ x) (S₀ x)} {U : ∀ x, Staged (S x) (S x)} (e : ∀ x, S₀ x ≃ S x)
    {bits : ∀ {x}, S x → List Bool} {held : ∀ {x}, S x → BitVec 𝒞.otherQubits}
    (h : T.Applies a 𝒞 input U₀ (fun s => bits (e _ s)) fun s => held (e _ s))
    (hU : ∀ x, (U₀ x).Along (e x) (e x) (U x)) : T.Applies a 𝒞 input U bits held := by
  obtain ⟨wf, plain, reads, one, room, fits, compiles⟩ := h
  exact ⟨wf, plain, reads, one, room, fun x s => by simpa using fits x ((e x).symm s),
    compiles.along Hardware.ignores_inOrder hU ⟨fun _ _ => rfl, fun x s off => (off ((e x).surjective s)).elim⟩
      ⟨fun _ _ => rfl, fun x s off => (off ((e x).surjective s)).elim⟩⟩

private theorem getD_padded (x u : List Bool) (b q : ℕ) :
    (x.takeD b false ++ u).getD q false = if q < b then x.getD q false else u.getD (q - b) false := by
  split_ifs with low
  · rw [List.getD_append _ _ _ _ (by simpa), List.getD_takeD low]
  · rw [List.getD_append_right _ _ _ _ (by simpa using low), List.takeD_length]

/-- The templates, with the number of their input qubits, are computed from the parameters, without the circuit `𝒞`. -/
theorem HStg.exists_template {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) {ι α : Type} [Enc α]
    {p : ι → α} {sz a o N c : ι → ℕ} (hN : PBd (Tape.shown p sz) N)
    {X : ι → Type} [∀ i, Enc (X i)] [∀ i, Enc.Injective (X i)] {A : ∀ i, X i → Type} [∀ i x, Enc (A i x)]
    [∀ i x, Nonempty (A i x)] {C : ∀ (𝓑 : Plug) i x, Staged (A i x × 𝓑.Regs 1) (A i x × 𝓑.Regs 1)}
    (ok : (QCtx.of (Tape.shown p sz)).Ok) {spell : ∀ i x, A i x → List Bool} {k : ι → ℕ}
    (spelt : Spelt (Tape.shown p sz) spell k)
    (h : @HStg ((QCtx.of (Tape.shown p sz)).reg X) WithHad.mode _ (.only WithHad.env) False a o N c (fun _ => 1) _ _
      (.when (A := fun j => A j.1 j.2.1) ⊤) (.when (A := fun j => A j.1 j.2.1) ⊤) (fun 𝓑 j => C 𝓑 j.1 j.2.1)
      (.only false)) :
    ∃ T : ι → ℕ × Template 𝒢.Gate, Poly (Tape.shown p sz) T ∧ (PBd (Tape.shown p sz) fun i => (T i).2.size) ∧
      ∀ i, (T i).2.calls = c i ∧
        (c i ≤ 3 → (∃ x u, ∀ q, (C (.single (.counter (a i) (o i) WithHad.env)) i x).mat q (u, fun _ => 0) ≠ 0 →
          q.2 0 = 0) → (T i).2.Once) ∧
        ∀ (G : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] (𝒞 : Common.QuantumCircuit G) (wf : 𝒞.WellFormed),
          𝒞.inputQubits = a i → 𝒞.outputQubits = o i →
            (T i).2.Applies (T i).1 𝒞 bitsOf (C (.single (𝒞.box wf 𝒞.blank WithHad.env)) i)
            (fun s => spell i _ s.1) fun s => s.2 0 := by
  let _ := WithHad.mode
  let _ := Among.only WithHad.env
  obtain ⟨words, known⟩ := words
  let word := words.withHad
  obtain ⟨b, w, D, poly, ⟨m, hm, cost⟩, spec⟩ := h.unit ok spelt WithHad
  refine ⟨fun i => (b i, word.template ((HUnit.mk (w i) _ (D i)).template WithHad)), poly.share fun both =>
      both.fst.mk (GateSet.Dictionary.poly_template (GateSet.Wording.fast_withHad known) both.snd),
    (((PBd.const 60).mul ((hN.add (.const 1)).mul hm)).add (.const 2)).of_le fun i => word.size_template.trans ?_,
    fun i => ?_⟩
  · have := HUnit.size_template_le (T := ⟨w i, 1, D i⟩) (G := WithHad)
    have := cost i
    dsimp only at *
    omega
  obtain ⟨wf, counted, src, carries⟩ := spec i
  have calls : (D i).calls = c i := by
    rw [HCirc.calls_eq_kinds, show (D i).kinds = _ from counted]
    simp
  refine ⟨word.calls_template.trans (HUnit.calls_template.trans calls), fun few ⟨x, u, back⟩ => ?_,
    fun G _ _ _ 𝒞 h𝒞 ha ho => word.applies_template ?_⟩
  · exact word.once_template (HUnit.Once.template ((carries _ (Plug.good_single rfl)).once_of_counter wf.wf
      (calls.trans_le few) (x := x) (u := (u, fun _ => 0)) rfl fun q ne _ place => Option.some.inj place ▸ back q ne))
  · rw [← ha, ← ho] at wf carries
    obtain ⟨place, bit, blank, regs, compiled⟩ := Plug.Carries.exists_placed (G' := WithHad) (U := ⟨w i, 1, D i⟩)
      (carries (.single (𝒞.box h𝒞 𝒞.blank WithHad.env)) (Plug.good_single rfl)) wf.wf wf injective_id Lined.keeps_id
      ((congrArg _ (HCirc.on_id _).symm).trans (HCirc.unroll_on ..))
    have fits := (HUnit.implements_template (G := WithHad) (E := WithHad.env) h𝒞 wf).fits
    refine ⟨wf.template, HJob.WF.plain_written wf.expand.job id,
      (HUnit.implements_template (E := WithHad.env) h𝒞 wf).reads, HUnit.r_template,
      (Nat.le_add_right ..).trans fits,
      fun x u => ⟨(src x u.1).1, (Nat.add_le_add_left (src x u.1).2 _).trans fits⟩, ?_⟩
    have lies (x u : List Bool) (hu : u.length ≤ b i) (g : Fin 1 → BitVec 𝒞.otherQubits) :
        place (Sum.elim (padTo _ x) (Sum.elim (padTo _ u) fun _ => false), g) =
          (Common.word _ (x.takeD (b i) false ++ u), fun _ => g 0) := by
      refine Prod.ext (BitVec.eq_of_getLsbD_eq fun q hq => ?_)
        (funext fun k => (regs ..).trans (congrArg g (Subsingleton.elim ..)))
      rw [Common.word, BitVec.getLsbD_ofFnLE, dite_eq_left hq, getD_padded]
      by_cases known : ∃ k, (Hole.wires (b i) (b i) (w i) k : ℕ) = q
      · obtain ⟨k | k | k, rfl⟩ := known <;> refine (bit ..).trans ?_
        · simp [padTo, Hole.wires]
        · simp [padTo, Hole.wires]
        · simp [Hole.wires, hu.trans (Nat.le_add_right ..), add_assoc]
      · have far : b i + b i ≤ q := by
          by_contra near
          obtain low | high := lt_or_ge q (b i)
          exacts [known ⟨.inl ⟨q, low⟩, rfl⟩, known ⟨.inr (.inl ⟨q - b i, by omega⟩), by simp [Hole.wires, high]⟩]
        refine (blank _ _ fun k same => known ⟨k, same⟩).trans ?_
        rw [Fin.val_mk, ite_eq_right (by omega), List.getD_eq_default _ _ (by omega)]
    convert compiled using 2 with z z <;> exact congrArg some (lies _ _ (src z.1 z.2.1).2 _).symm

end QL
