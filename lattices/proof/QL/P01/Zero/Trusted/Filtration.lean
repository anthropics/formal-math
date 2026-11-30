/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Decode.Trusted
public import QL.P01.Zero.Trusted.Verify
import QL.P01.MaxSlope.Exist
public import QL.P01.Counts.Theorems.ExactTheoremA

/-! # Theorem A (b), Remark 24.7, Corollary 24.8 and Corollary 9.9 on the trusted machine -/

public section

namespace QL.ModuleLattices

open Alg Machine

/-- Verify accepts. -/
@[expose] def ModuleLattice.Verify [Part3.Apps] (Λ : ModuleLattice) (o : Λ.Output) : Prop :=
  Λ.valid.Verify (o.1.map (listSpan ℤ)) o.2

/-- The classical program `V` executes Verify within `β^C` steps. -/
structure IsVerify (V : Crypto.Prog Empty Empty) (C : ℕ) : Prop extends
    Judges V C (fun p : Σ Λ : ModuleLattice, Λ.Output => (p.1.data, p.2)) fun p => p.1.Verify p.2 where
  executes : ∀ (Λ : ModuleLattice) o, MapsBy V C (Λ.data, o) (Λ.verify o)

open Classical in
theorem exists_verify : ∃ᵈ (V : Source) (C₀ : ℕ), ∀ C, C₀ ≤ C → IsVerify V.plain C :=
  have h := Poly.given (x := fun p : Σ Λ : ModuleLattice, Λ.Output => (p.1.data, p.2))
  have hq := Poly.filtQuery h.fst
  have ⟨V, C₀, runs⟩ := Feas.exists_judge (t := fun p : Σ Λ : ModuleLattice, Λ.Output => p.1.verify p.2)
    (P := fun p => p.1.Verify p.2)
    (Feas.verifyQuery (fun p : Σ Λ : ModuleLattice, Λ.Output => p.1.valid)
      (fun p : Σ Λ : ModuleLattice, Λ.Output => p.1.one_le_k) hq
      (h.snd.fst.list_map (poly_listSpan (.fin hq.un_filtQuery_r.weaken) .var)) h.snd.snd)
    fun p => (p.1.valid.verify_sure _ _).mono fun _ verdict => Bool.eq_iff_iff.2 (verdict.trans decide_eq_true_iff.symm)
  ⟨V, C₀, fun C hC => ⟨(runs C hC).1, fun Λ o => (runs C hC).2 ⟨Λ, o⟩⟩⟩

theorem ModuleLattice.Verify.hasFiltration [Part3.Apps] {Λ : ModuleLattice} {o : Λ.Output} (h : Λ.Verify o) :
    Λ.HasFiltration o.1 := Λ.hasFiltration_iff.2 (h.eq Λ.valid Λ.one_le_k)

/-- The length of a certificate. -/
theorem ModuleLattice.length_cert_le (Λ : ModuleLattice) {π : List Bool} {c C : ℕ} (hC : c ≤ C)
    (h : leafCount π ≤ (2 * Λ.query.k * Λ.n) ^ (c * Λ.query.k ^ 2) * (bitsOf Λ.data).length ^ c) :
    π.length ≤ (2 * Λ.k * Λ.n) ^ (C * Λ.k ^ 2) * (bitsOf Λ.data).length ^ C := by
  have bits : 0 < (bitsOf Λ.data).length := (BinaryTree.size_pos _).trans_le (leafCount_le_length_bitsOf Λ.data)
  have base := Nat.mul_pos (Nat.mul_pos two_pos Λ.one_le) Λ.one_le_n
  rw [Λ.query_k] at h
  exact ((length_lt_leafCount π).le.trans h).trans (by gcongr)

/-- Theorem A (b) and Corollary 24.8 hold of every program that decides Verify, for the constants from `C₀` on. -/
@[expose] def VerifierFrom (C₀ : ℕ) : Prop := ∀ V C, C₀ ≤ C → IsVerify V C → Verifier V C

private theorem verifierFrom {c : ℕ} (hc : ∀ (x : ModLat) (β : ℕ), leafCount x ≤ β → ∃ π : x.1.Cert,
    leafCount π ≤ (2 * x.1.k * x.1.n) ^ (c * x.1.k ^ 2) * β ^ c ∧ x.2.1.Verify (filtrationOf x.1.q.G) π) :
    VerifierFrom c := fun _ _ hC h =>
  ⟨h.time, h.executes, fun Λ Y w hY => h.rejects ⟨Λ, Y, w⟩ (mt (·.hasFiltration) hY), fun Λ Y hY =>
    have ⟨π, short, accepted⟩ := hc ⟨Λ.query, Λ.valid, Λ.one_le_k⟩ _ Λ.leafCount_query_le
    ⟨π, Λ.length_cert_le hC short, h.accepts ⟨Λ, Y, π⟩ (Λ.hasFiltration_iff.1 hY ▸ accepted :)⟩⟩

theorem exists_verifier : ∃ᵈ C₀ : ℕ, VerifierFrom C₀ :=
  have ⟨c, hc⟩ := exists_certificate
  ⟨c, verifierFrom hc⟩

/-- As `exists_verifier`, by the second proof of Corollary 24.8 (Section 25.6). -/
theorem exists_verifier_of_duality : ∃ᵈ C₀ : ℕ, VerifierFrom C₀ :=
  have ⟨c, hc⟩ := exists_certificate_of_duality
  ⟨c, verifierFrom hc⟩

theorem _root_.QL.Poly.plain {Γ : Ctx} {Λ : Γ.ι → ModuleLattice} {r : ∀ i, (Λ i).query.Chain × (Λ i).query.Cert}
    (h : Poly Γ r) : Poly Γ fun i => (Λ i).plain (r i) :=
  .mk (h.fst.list_map (.basisRows .var)) h.snd

theorem ModuleLattice.isHNF_plain (Λ : ModuleLattice) (r : Λ.query.Chain × Λ.query.Cert) :
    ∀ W ∈ (Λ.plain r).1, IsHNF (.of W.get) := List.forall_mem_map.2 fun W _ => isHNF_basisRows W

theorem ModuleLattice.verify_plain [Part3.Apps] (Λ : ModuleLattice) {r : Λ.query.Chain × Λ.query.Cert}
    (v : Λ.valid.Verify r.1 r.2) : Λ.Verify (Λ.plain r) := by
  simpa [ModuleLattice.Verify, ModuleLattice.plain, Function.comp_def, listSpan_basisRows] using v

theorem IsVerify.plain {V C c} (hV : IsVerify V C) (hC : c ≤ C) {Λ : ModuleLattice}
    {r : Λ.query.Chain × Λ.query.Cert} (v : Λ.valid.Verify r.1 r.2)
    (le : leafCount r.2 ≤ (2 * Λ.query.k * Λ.n) ^ (c * Λ.query.k ^ 2) * (bitsOf Λ.data).length ^ c) :
    Λ.HasFiltration (Λ.plain r).1 ∧ Λ.IsCertificate V C (Λ.plain r).1 (Λ.plain r).2 :=
  ⟨(Λ.verify_plain v).hasFiltration, Λ.length_cert_le hC le, hV.accepts ⟨Λ, _⟩ (Λ.verify_plain v)⟩

/-- The algorithm `stop`, its output written as rows and a bit string. -/
@[expose]
noncomputable def filtText (stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))) (Λ : ModuleLattice) :
    Alg runSig (Option Λ.Output) :=
  (stop Λ.query).bind fun o => .pure (o.map Λ.plain)

/-- PAPER. Remark 24.7, first sentence: whatever the oracles answer, Verify accepts the output of Find, which is the
canonical filtration. The constants: `ModuleLattices.constants_named`. -/
theorem findIsCorrect [Part3.Apps] : ∀ (Λ : ModuleLattice) (o : Λ.Output), Λ.find.Out ⊤ o →
    (∀ b, (Λ.verify (S := noInterface) o).Out ⊤ b ↔ b = true) ∧ Λ.HasFiltration o.1 := by
  rintro Λ _ ⟨o, out, rfl⟩
  have accepted : Λ.Verify (Λ.plain o) := Λ.verify_plain (Λ.valid.find_sure Λ.one_le_k _ o out).2
  have only (b) (h : (Λ.verify (S := noInterface) (Λ.plain o)).Out ⊤ b) : b = true :=
    (Λ.valid.verify_sure _ _ b h).2 accepted
  obtain ⟨b, halts⟩ : ∃ b, (Λ.verify (S := noInterface) (Λ.plain o)).Out ⊤ b := Λ.valid.exists_out_verify ..
  exact ⟨fun b' => ⟨only b', fun e => e ▸ only b halts ▸ halts⟩, accepted.hasFiltration⟩

variable {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))} (h : Certifies stop)
include h

private theorem prompt_filtText :
    Long.Prompt (budgeted (fun Λ : ModuleLattice => Λ.n) (·.k) fun Λ => enc Λ.data) (filtText stop) :=
  have timed := h.promptIn (budgeted (fun Λ : ModuleLattice => Λ.n) (·.k) fun Λ => enc Λ.data) (·.query)
    (fun Λ => ⟨Λ.valid, Λ.one_le_k⟩) (.filtQuery polyT_budgeted)
    (.of_budget ((pbd_budgeted.pow 100).of_le fun Λ => Λ.query_k ▸ budget_max_two_le Λ.one_le_k))
  timed.map (.option_map .var (.plain .var))

private theorem fail_filtText (Λ) : (filtText stop Λ).prob runLaws (· = none) ≤ 1 / 2 :=
  le_trans (le_of_eq (by rw [filtText, prob_bind_pure]; simp)) (h.fail _ Λ.valid Λ.one_le_k)

/-- The certificates have at most `(2kn)^(c k²) β^c` bits. -/
private theorem exists_short : ∃ᵈ c : ℕ, ∀ (Λ : ModuleLattice) r, (stop Λ.query).Out runLaws.ans (some r) →
    leafCount r.2 ≤ (2 * Λ.query.k * Λ.n) ^ (c * Λ.query.k ^ 2) * (bitsOf Λ.data).length ^ c := by
  let Γ := roomy (fun Λ : ModuleLattice => (2 * Λ.query.k * Λ.n) ^ Λ.query.k ^ 2) fun Λ => Λ.data
  obtain ⟨z, hz, short⟩ := h.short Γ (·.query) (fun Λ => ⟨Λ.valid, Λ.one_le_k⟩) (Poly.filtQuery poly_roomy) pbd_roomy
  obtain ⟨c, hc⟩ := hz.exists_mul_pow (by decide) fun Λ =>
    (ModLat.large ⟨_, Λ.valid, Λ.one_le_k⟩).trans_eq (congrArg _ Λ.leafCount_query)
  refine ⟨c, fun Λ r out => (short Λ r.2 ⟨r.1, out⟩).trans ((hc Λ).trans ?_)⟩
  rw [mul_comm c, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (leafCount_le_length_bitsOf Λ.data)) c

/-- Theorem A (b), Corollary 24.8 and Corollary 9.9, of programs that carry out Verify and `stop`. -/
theorem exists_filtrates : ∃ᵈ x : CheckedProg, Verifier x.verifier x.C ∧ Filtration x.prog x.verifier x.C ∧
    Long.RunsAll (·.n) (·.k) (·.data) (filtText stop) (fun Λ => enc (Λ.n, Λ.k)) x.source x.C := by
  obtain ⟨V, C₁, isVerify⟩ := exists_verify
  obtain ⟨C₂, verifier⟩ := exists_verifier
  obtain ⟨c, short⟩ := exists_short h
  have hx := Poly.given (x := fun Λ : ModuleLattice => Λ.data)
  obtain ⟨P, C₃, carries⟩ := (prompt_filtText h).carries (·.one_le_n) (·.one_le) 1
    hx.ringDegree hx.filtQuery.un_filtQuery_k.toPoly (·.query_k.ge) (fun Λ => Λ.query_k.le.trans_eq (one_mul _).symm)
    (key := fun Λ => enc (Λ.n, Λ.k)) (by simpa only [ModuleLattice.query_k] using .of_enc id)
  have hV := isVerify (max (max C₁ C₂) (max (c + 1) C₃)) (by omega)
  replace carries := carries (max (max C₁ C₂) (max (c + 1) C₃)) (by omega)
  refine ⟨⟨P, V, _⟩, verifier _ _ (by dsimp only; omega) hV,
    fun Λ κ hκ => carries.solvesWithin hκ ⟨?_, fail_filtText h Λ⟩, carries⟩
  rintro _ ⟨_ | r, out, rfl⟩ _ ⟨⟩
  exact (hV.plain (by omega) (h.sure _ Λ.valid Λ.one_le_k _ out r rfl).2 (short Λ r out)).imp_left
    (.intro (Λ.isHNF_plain r))

end QL.ModuleLattices
