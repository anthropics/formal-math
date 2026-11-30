/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Spec.HostProgram
public import Crypto.Machine.MapNames

/-! # A host whose text is translated instruction by instruction is a host -/

namespace Crypto

variable {Ω Ω' Ω'' Ξ M N N' : Type}

/-- The binding `same o'` if a name `o'` is given, else the code `P`. -/
@[expose] public def Binding.sameOr (P : Prog Ω Ξ) : Option N → Binding Ω Ξ N
  | none => .code P
  | some o => .same o

@[simp] public theorem Binding.sameOr_none (P : Prog Ω Ξ) : sameOr P (none : Option N) = .code P := rfl

@[simp] public theorem Binding.sameOr_some (P : Prog Ω Ξ) (o : N) : sameOr P (some o) = .same o := rfl

/-- The binding with `φ` applied to its code; a name `o` that is handed on is now called `f o`. -/
@[expose] public def Binding.respell (φ : Prog Ω Ξ → Prog Ω' Ξ) (f : N → Option N') : Binding Ω Ξ N → Binding Ω' Ξ N'
  | .code P => .code (φ P)
  | .same o => .sameOr .nil (f o)

/-- `φ` translates instruction by instruction, also in the code that a text binds. It calls `f o` a name `o` that is
handed on, and leaves a guest alone unless it drops a name that the guest is handed. -/
public structure Prog.Respells (φ : Prog Ω Ξ → Prog Ω' Ξ) (f : Ω → Option Ω') : Prop where
  nil : φ .nil = .nil
  cons i : ∃ i', ∀ P, φ (.cons i P) = .cons i' (φ P)
  text {N Q : Type} [Fintype N] [Fintype Q] [DecidableEq N] [DecidableEq Q] wid emb (B : Prog N Q)
      (h : N → Binding Ω Ξ Ω) (hq : Q → Binding Ω Ξ Ξ) fr a P : (∀ o o', h o = .same o' → f o' ≠ none) →
    φ (.cons (.call (.text wid emb B h hq fr) a) P) =
      .cons (.call (.text wid emb B (fun o => (h o).respell φ f) (fun o => (hq o).respell φ some) fr) a) (φ P)

section
variable (φ : Prog Ω Ξ → Prog Ω' Ξ) (f : Ω → Option Ω')

/-- An instruction of the host that is not the call of a marker or of a text, before `P`. -/
public abbrev Instr.besides (i : Instr Ω Ξ) (P : Prog (Ω' ⊕ M) Ξ) : Prog (Ω' ⊕ M) Ξ :=
  ((φ (.cons i .nil)).plugNames fun o => .name (.inl o)).append P

variable (κ : N → Ω ⊕ M)

mutual
/-- The body of a host under `φ`; `κ` tells its names from its markers, which stay. -/
@[expose] public def Prog.besides : Prog N Ξ → Prog (Ω' ⊕ M) Ξ
  | .nil => .nil
  | .cons (.call (.name o) a) P =>
      (κ o).elim (fun o => Instr.besides φ (.call (.name o) a)) (fun j => .cons (.call (.name (.inr j)) a)) P.besides
  | .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb B h hq fr) a) P =>
      .cons (.call (.text wid emb B (fun o => (h o).besides fun o => (κ o).elim (f · |>.map .inl) (some <| .inr ·))
        (fun o => (hq o).besides some) fr) a) P.besides
  | .cons (.atom u) P => Instr.besides φ (.atom u) P.besides
  | .cons (.aje a b t) P => Instr.besides φ (.aje a b t) P.besides
  | .cons (.qgate g rs) P => Instr.besides φ (.qgate g rs) P.besides
  | .cons (.measure d a) P => Instr.besides φ (.measure d a) P.besides
  | .cons (.qcall x a) P => Instr.besides φ (.qcall x a) P.besides
  | .cons (.jmp t) P => Instr.besides φ (.jmp t) P.besides
  | .cons (.jz d t) P => Instr.besides φ (.jz d t) P.besides
/-- The same in the code of a binding. -/
@[expose] public def Binding.besides {L L' : Type} (g : L → Option L') : Binding N Ξ L → Binding (Ω' ⊕ M) Ξ L'
  | .code P => .code P.besides
  | .same o => .sameOr .nil (g o)
end

end

/-- The host program is not the bare guest. -/
@[expose] public def HostProgram.Hosts {Ωg Ξg : Type} : {Ω Ξ : Type} → HostProgram Ωg Ξg Ω Ξ → Prop
  | _, _, .guest => False
  | _, _, .host (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) .. => True

public theorem HostProgram.Hosts.comp {Ωg Ξg Ωm Ξm : Type} : {Ω Ξ : Type} → {outer : HostProgram Ωm Ξm Ω Ξ} →
    outer.Hosts → (inner : HostProgram Ωg Ξg Ωm Ξm) → (outer.comp inner).Hosts
  | _, _, .host (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) .., _, _ => trivial

/-- The host under `φ`, the names that it hands on under `f`. -/
@[expose] public def HostProgram.respell {Ωg Ξg : Type} : {Ω Ξ : Type} → (Prog Ω Ξ → Prog Ω' Ξ) →
    (Ω → Option Ω') → (H : HostProgram Ωg Ξg Ω Ξ) → H.Hosts → HostProgram Ωg Ξg Ω' Ξ
  | _, _, φ, f, .host (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) sites wid emb h hq frame body inner, _ =>
    .host sites wid emb (fun j o => (h j o).respell φ f) (fun j o => (hq j o).respell φ some) frame
      (body.besides φ f id) inner

namespace Prog.Respells

variable {φ : Prog Ω Ξ → Prog Ω' Ξ} {f : Ω → Option Ω'}

public theorem cons_eq (hφ : Respells φ f) (i : Instr Ω Ξ) (P : Prog Ω Ξ) :
    φ (.cons i P) = (φ (.cons i .nil)).append (φ P) := by
  obtain ⟨i', e⟩ := hφ.cons i
  rw [e, e, hφ.nil]
  rfl

public theorem mapNames (f : Ω → Ω') : Respells (Prog.mapNames (Ξ := Ξ) f id) (some ∘ f) := by
  refine ⟨rfl, fun i => ⟨i.mapNames f id, fun _ => rfl⟩, fun _ _ _ h hq _ _ _ _ => ?_⟩
  simp only [Prog.mapNames, Instr.mapNames, Callee.mapNames]
  congr 3 <;> funext o
  exacts [by cases h o <;> rfl, by cases hq o <;> rfl]

public theorem comp {ψ : Prog Ω' Ξ → Prog Ω'' Ξ} {g} (hφ : Respells φ f) (hψ : Respells ψ g) :
    Respells (fun P => ψ (φ P)) fun o => (f o).bind g := by
  refine ⟨by rw [hφ.nil, hψ.nil], fun i => ?_, fun _ _ _ h hq _ _ _ kept => ?_⟩
  · obtain ⟨i', e⟩ := hφ.cons i
    exact (hψ.cons i').imp fun _ e' P => by rw [e, e']
  have named o : (∃ P, h o = .code P) ∨ ∃ o₀ o₁, h o = .same o₀ ∧ f o₀ = some o₁ ∧ g o₁ ≠ none := by
    rcases e : h o with _ | o₀
    exacts [.inl ⟨_, rfl⟩, .inr ⟨o₀, by simpa using kept o _ e⟩]
  rw [hφ.text _ _ _ _ _ _ _ _ fun o _ e => mt (congrArg (·.bind g)) (kept o _ e), hψ.text]
  · congr 3 <;> funext o
    · obtain ⟨_, e⟩ | ⟨_, _, e, e', -⟩ := named o <;> simp [Binding.respell, *]
    · cases hq o <;> rfl
  · intro o o' same
    obtain ⟨_, e⟩ | ⟨_, _, e, e', _⟩ := named o <;> simp_all [Binding.respell]

private theorem text_of_withholds (hφ : Respells φ f) {N Q : Type} [Fintype N] [Fintype Q] [DecidableEq N]
    [DecidableEq Q] {wid emb} {B : Prog N Q} {h hq fr a P}
    (own : (Prog.cons (.call (.text wid emb B h hq fr) a) P).Withholds (f · = none)) :
    φ (.cons (.call (.text wid emb B h hq fr) a) P) =
      .cons (.call (.text wid emb B (fun o => (h o).respell φ f) (fun o => (hq o).respell φ some) fr) a) (φ P) :=
  hφ.text _ _ _ _ _ _ _ _ fun o _ e => by simpa only [e, Binding.Withholds] using own.1 o

private theorem plugNames_besides (hφ : Respells φ f) (c : M → Callee Ω' Ξ) (i : Instr Ω Ξ) {P Q}
    (rest : φ P = Q.plugNames (Sum.elim .name c)) :
    φ (.cons i P) = (Instr.besides φ i Q).plugNames (Sum.elim .name c) := by
  obtain ⟨i', e⟩ := hφ.cons i
  rw [Instr.besides, e, e, hφ.nil, rest]
  simp only [Prog.plugNames, append, Instr.plugNames_plugNames (φ := Sum.inl) (τ := Sum.elim .name c) fun _ => rfl]

section
variable {Ωm Ξm : Type} [Fintype Ωm] [Fintype Ξm] [DecidableEq Ωm] [DecidableEq Ξm] {wid : M → Ωm → ℕ × ℕ}
  {emb : M → Ξm → Ωm} {G : M → Prog Ωm Ξm} {h : M → Ωm → Binding Ω Ξ Ω} {hq : M → Ξm → Binding Ω Ξ Ξ}
  {frame : M → Callee.Frame} {κ : N → Ω ⊕ M}

local notation "sites" => fun j => Callee.text (wid j) (emb j) (G j) (h j) (hq j) (frame j)
local notation "sites'" => fun j => Callee.text (wid j) (emb j) (G j) (fun o => Binding.respell φ f (h j o))
  (fun o => Binding.respell φ some (hq j o)) (frame j)

mutual
/-- `φ` commutes with putting texts in the place of the markers. -/
private theorem plugNames (hφ : Respells φ f) : (P : Prog N Ξ) →
    (P.plugNames fun o => (κ o).elim .name sites).Withholds (f · = none) →
    φ (P.plugNames fun o => (κ o).elim .name sites) = (P.besides φ f κ).plugNames (Sum.elim .name sites')
  | .nil, _ => hφ.nil
  | .cons (.call (.name o) a) P, own => by
    rw [besides, Prog.plugNames, Instr.plugNames, Callee.plugNames] at *
    generalize κ o = o at *
    cases o
    · exact hφ.plugNames_besides _ _ (hφ.plugNames P own)
    · exact (hφ.text_of_withholds own).trans (congrArg _ (hφ.plugNames P own.2.2))
  | .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb B h hq fr) a) P, own => by
    refine (hφ.text_of_withholds own).trans ?_
    simp only [Prog.plugNames, Instr.plugNames, Callee.plugNames, besides, hφ.plugNames P own.2.2]
    congr 3 <;> funext o
    · refine hφ.plugBound (h o) (own.1 o) fun o => ?_
      rcases κ o with o | j
      · cases e : f o <;> simp [Binding.respell, Binding.plugNames, Prog.plugNames, e]
      · exact congrArg Binding.code hφ.nil
    · exact hφ.plugBound (hq o) (own.2.1 o) fun _ => rfl
  | .cons (.atom _) P, own | .cons (.aje ..) P, own | .cons (.qgate ..) P, own | .cons (.measure ..) P, own
  | .cons (.qcall ..) P, own | .cons (.jmp _) P, own | .cons (.jz ..) P, own =>
    hφ.plugNames_besides _ _ (hφ.plugNames P own)
/-- The same for a binding. -/
private theorem plugBound (hφ : Respells φ f) {L L₁ L₂ L₃ : Type} {τ : L → Binding Ω Ξ L₁} {g : L₁ → Option L₃}
    {g' : L → Option L₂} {τ' : L₂ → Binding Ω' Ξ L₃} {m : L₁ → Prop} : (b : Binding N Ξ L) →
    (b.plugNames (fun o => (κ o).elim .name sites) τ).Withholds (f · = none) m →
    (∀ o, (τ o).respell φ g = (Binding.sameOr .nil (g' o)).plugNames (Sum.elim .name sites') τ') →
    (b.plugNames (fun o => (κ o).elim .name sites) τ).respell φ g =
      (b.besides φ f κ g').plugNames (Sum.elim .name sites') τ'
  | .code P, own, _ => congrArg Binding.code (hφ.plugNames P own)
  | .same o, _, same => same o
end

end

end Prog.Respells

/-- A host that hands on no name which `φ` drops. -/
public theorem HostProgram.plug_respell {Ωg Ξg : Type} : {Ω Ξ : Type} → {φ : Prog Ω Ξ → Prog Ω' Ξ} →
    {f : Ω → Option Ω'} → Prog.Respells φ f → (H : HostProgram Ωg Ξg Ω Ξ) → (hosts : H.Hosts) → {A : Prog Ωg Ξg} →
    (H.plug A).Withholds (f · = none) → (H.respell φ f hosts).plug A = φ (H.plug A)
  | _, _, _, _, hφ, .host (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) (body := body) .., _, _, own =>
    (hφ.plugNames (κ := id) body own).symm

end Crypto
