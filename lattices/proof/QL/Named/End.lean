/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P01.Main.ModuleLWE
import QL.P01.KEM.Key
import QL.P01.KEM.Message
import QL.P01.KEM.DSA
import QL.Named.Stop
import QL.Named.Shared.Reports

/-! # Theorem C (a) applied to keys of Module-LWE and to the families of Section 12.5 for ML-KEM and ML-DSA

Named programs; the end theorem is `ModuleLattices.all_named`. -/

namespace QL.MLWE

open Crypto Machine

/-- The program that returns one key, over the algorithm of Corollary 9.9 with the data `z`. -/
def keyFinderOver (z : StopData) (D m C : ℕ) : QuasiProg from exists_moduleLWE z D m C

/-- The program that returns the list of all keys, over the algorithm of Corollary 9.9 with the data `z`. -/
def keyListerOver (z : StopData) (D m : ℕ) (C : ℚ) : QuasiProg from exists_moduleLWEList z D m C

/-- The program that returns one key. -/
def keyFinder : ℕ → ℕ → ℕ → QuasiProg := keyFinderOver paperData

/-- The program that returns the list of all keys. -/
def keyLister : ℕ → ℕ → ℚ → QuasiProg := keyListerOver paperData

section
variable {stop z}

/-- The program carries out the paper's algorithm and solves Module-LWE, every constant being named. -/
private theorem keyFinderOver_spec (hs : Certifies.By stop z) : ∀ D m C : ℕ, 1 ≤ D → 1 ≤ m → 2 ^ (D + m) < C →
    let x := keyFinderOver z D m C
    RunsTold stop (1 + m * D + m + (1 + (D + m))) x (keyText D m C) ∧
      ModuleLWE D m x.prog x.steps x.steps C (fromN (D + m) (etaOf C (D + m))) 1 (3 * (D + m))
        (probK (etaOf C (D + m))) x.K x.d x.c := by named

/-- The program carries out the paper's algorithm and lists all keys, every constant being named. -/
private theorem keyListerOver_spec (hs : Certifies.By stop z) : ∀ (D m : ℕ) (C : ℚ), 1 ≤ D → 1 ≤ m → 1 < C →
    let x := keyListerOver z D m C
    RunsTold stop (1 + m * D + m + (1 + listLen (gammaOf C (D + m)) * (1 + (D + m)))) x
      (listText D m C (listLen (gammaOf C (D + m)))) ∧
      ModuleLWEList D m x.prog x.steps x.steps C (listLen (gammaOf C (D + m))) (fromN (D + m) (etaOf C (D + m))) 1
        (3 * (D + m)) (probK (etaOf C (D + m))) x.K x.d x.c := by named

variable [Sampler.Supplier] {T}

/-- AUXILIARY. One key. -/
theorem moduleKey_over (hs : Certifies.By stop z) (paper : Budgeted stop T) :
    @ModuleLattices.End.ModuleKey _ (settings T) _ fun D m C => (keyFinderOver z D m C).quasi := by
  have h := keyFinderOver_spec hs
  generalize keyFinderOver z = x at h ⊢
  dsimp only [ModuleLattices.End.ModuleKey, QuasiProg.quasi]
  exact ⟨fun D m C hD hm hC => ⟨_, _, _, _, _, (h D m C hD hm hC).2⟩,
    fun D m C hD hm hC => (h D m C hD hm hC).1.familyText paper⟩

/-- AUXILIARY. All keys. -/
theorem moduleList_over (hs : Certifies.By stop z) (paper : Budgeted stop T) :
    @ModuleLattices.End.ModuleList _ (settings T) _ fun D m C => (keyListerOver z D m C).quasi := by
  have h := keyListerOver_spec hs
  generalize keyListerOver z = x at h ⊢
  dsimp only [ModuleLattices.End.ModuleList, QuasiProg.quasi]
  exact ⟨fun D m C hD hm hC => ⟨_, _, _, _, _, _,
    fun h2 => listLen_eq_one ((gammaOf_spec hC (by omega)).2.2.2.2 h2), (h D m C hD hm hC).2⟩,
    fun D m C hD hm hC => ⟨_, (h D m C hD hm hC).1.familyText paper⟩⟩

end

/-- `keyFinder` solves Module-LWE, every constant being named. That it executes the paper's algorithm is a part of
`ModuleLattices.all_named`. -/
theorem moduleLWE_named (D m C : ℕ) (hD : 1 ≤ D) (hm : 1 ≤ m) (hC : 2 ^ (D + m) < C) :
    let x := keyFinder D m C
    ModuleLWE D m x.prog x.steps x.steps C (fromN (D + m) (etaOf C (D + m))) 1 (3 * (D + m))
      (probK (etaOf C (D + m))) x.K x.d x.c := by
  obtain ⟨_, _, -, hs⟩ := paperData_spec
  rw [keyFinder]
  exact (keyFinderOver_spec hs D m C hD hm hC).2

/-- `keyLister` lists all keys, every constant being named. That it executes the paper's algorithm is a part of
`ModuleLattices.all_named`. -/
theorem moduleLWEList_named (D m : ℕ) (C : ℚ) (hD : 1 ≤ D) (hm : 1 ≤ m) (hC : 1 < C) :
    let x := keyLister D m C
    ModuleLWEList D m x.prog x.steps x.steps C (listLen (gammaOf C (D + m))) (fromN (D + m) (etaOf C (D + m))) 1
      (3 * (D + m)) (probK (etaOf C (D + m))) x.K x.d x.c := by
  obtain ⟨_, _, -, hs⟩ := paperData_spec
  rw [keyLister]
  exact (keyListerOver_spec hs D m C hD hm hC).2

end QL.MLWE

/-! ## The families of ML-KEM (`n ≥ 2^29`, `n ≥ 2^30`) -/

namespace QL.KEM

open MLWE

section
variable (z : StopData)

/-- The program that recovers `dk`, for rank `k`, `η₁` and the numbers `γ₀`, `η` of Theorem C. -/
def keyFinder (k η₁ : ℕ) (γ₀ η : ℚ) : QuasiProg from exists_keyRecoveryInFamily z k η₁ γ₀ η

/-- The program that recovers the message. -/
def messageFinder (k η₁ dv : ℕ) (ωsq γ₀ η : ℚ) : QuasiProg from exists_messageRecoveryInFamily z k η₁ dv ωsq γ₀ η

/-- The programs for the families of ML-KEM-512, -768 and -1024, over the algorithm of Corollary 9.9 with the data
`z`. -/
def keyProgramOver : ℕ → QuasiProg
  | 2 => keyFinder z 2 3 (291 / 200) (1 / 64)
  | 3 => keyFinder z 3 2 (137 / 100) (1 / 10)
  | _ => keyFinder z 4 2 (1271 / 1000) (1 / 256)

@[inherit_doc keyProgramOver] def messageProgramOver : ℕ → QuasiProg
  | 2 => messageFinder z 2 3 4 (193 / 150) (171 / 125) (1 / 80)
  | 3 => messageFinder z 3 2 4 (193 / 100) (1241 / 1000) (1 / 128)
  | _ => messageFinder z 4 2 5 (1387 / 1000) (117 / 100) (1 / 200)

end

/-- The programs for the families of ML-KEM-512, -768 and -1024. -/
def keyProgram : ℕ → QuasiProg := keyProgramOver paperData
@[inherit_doc keyProgram] def messageProgram : ℕ → QuasiProg := messageProgramOver paperData

variable {stop z}

/-- `keyFinder` carries out `keyText` and recovers the key. -/
private theorem keyFinder_spec (hs : Certifies.By stop z) :
    ∀ (k η₁ : ℕ) (γ₀ η : ℚ) (a₀ k' E c₀), KeyNumbers k η₁ a₀ k' E c₀ γ₀ η →
    let x := keyFinder z k η₁ γ₀ η
    Serves stop k x (keyText k η₁ γ₀ η) ∧
      KeyRecoveryInFamily k η₁ x.prog x.steps (2 ^ a₀) k' x.K x.d x.c := by named

/-- `messageFinder` carries out `messageText` and recovers the message. -/
private theorem messageFinder_spec (hs : Certifies.By stop z) : ∀ (k η₁ dv : ℕ) (ωsq γ₀ η : ℚ) (R a₀ k' M E c₀),
    MessageNumbers k η₁ dv R a₀ k' M E c₀ ωsq γ₀ η →
    let x := messageFinder z k η₁ dv ωsq γ₀ η
    Serves stop k x (messageText k η₁ 2 dv ωsq γ₀ η) ∧
      MessageRecoveryInFamily k η₁ 2 dv R (1.005 * M) x.prog x.steps (2 ^ a₀) k' x.K x.d x.c := by named

variable [Sampler.Supplier] {T}

/-- AUXILIARY. Keys, in the families, `n ≥ 2^29`. -/
theorem keysInFamilies_over (hs : Certifies.By stop z) (paper : Budgeted stop T) :
    @ModuleLattices.End.KeysInFamilies _ (settings T) _ fun k => (keyProgramOver z k).quasi := by
  have h := keyFinder_spec hs
  unfold keyProgramOver
  generalize keyFinder z = x at h ⊢
  dsimp only [ModuleLattices.End.KeysInFamilies, QuasiProg.quasi]
  obtain ⟨t₂, h₂⟩ := h _ _ _ _ _ _ _ _ keyNumbers512
  obtain ⟨t₃, h₃⟩ := h _ _ _ _ _ _ _ _ keyNumbers768
  obtain ⟨t₄, h₄⟩ := h _ _ _ _ _ _ _ _ keyNumbers1024
  exact ⟨⟨h₂, h₃, h₄⟩, t₂.familyText paper, t₃.familyText paper, t₄.familyText paper⟩

/-- AUXILIARY. Messages, in the families, `n ≥ 2^30`. -/
theorem messagesInFamilies_over (hs : Certifies.By stop z) (paper : Budgeted stop T) :
    @ModuleLattices.End.MessagesInFamilies _ (settings T) _ fun k => (messageProgramOver z k).quasi := by
  have h := messageFinder_spec hs
  unfold messageProgramOver
  generalize messageFinder z = x at h ⊢
  dsimp only [ModuleLattices.End.MessagesInFamilies, QuasiProg.quasi]
  obtain ⟨t₂, h₂⟩ := h _ _ _ _ _ _ _ _ _ _ _ _ messageNumbers512
  obtain ⟨t₃, h₃⟩ := h _ _ _ _ _ _ _ _ _ _ _ _ messageNumbers768
  obtain ⟨t₄, h₄⟩ := h _ _ _ _ _ _ _ _ _ _ _ _ messageNumbers1024
  exact ⟨⟨h₂, h₃, h₄⟩, t₂.familyText paper, t₃.familyText paper, t₄.familyText paper⟩

end QL.KEM

/-! ## The families of ML-DSA (`n ≥ 2^30`) -/

namespace QL.DSA

open MLWE KEM

/-- The program that finds a signing key, for `k` rows, `l` columns, `η₁` and the numbers `ω²`, `γ₀`, `η` of Theorem
C. -/
def signingKeyFinder (z : StopData) (k l η₁ : ℕ) (ωsq γ₀ η : ℚ) : QuasiProg from
  DSA.exists_keyRecoveryInFamily z k l η₁ ωsq γ₀ η

/-- The programs for the families of ML-DSA-44, -65 and -87, over the algorithm of Corollary 9.9 with the data `z`. -/
def signingKeyProgramOver (z : StopData) : ℕ → QuasiProg
  | 4 => signingKeyFinder z 4 4 2 (5620369 / 2) (26 / 25) (1 / 100)
  | 6 => signingKeyFinder z 6 5 4 (8430561 / 10) (26 / 25) (1 / 100)
  | _ => signingKeyFinder z 8 7 2 (5620369 / 2) (26 / 25) (1 / 100)

/-- The programs for the families of ML-DSA-44, -65 and -87. -/
def signingKeyProgram : ℕ → QuasiProg := signingKeyProgramOver paperData

variable {stop z}

/-- `signingKeyFinder` carries out `keyText` and finds a signing key. -/
private theorem signingKeyFinder_spec (hs : Certifies.By stop z) : ∀ (k l η₁ : ℕ) (ωsq γ₀ η : ℚ) (k' E c₀),
    (dsaKey k l η₁).Meets E c₀ ωsq γ₀ η 30 k' → η₁ ≤ 4 →
    let x := signingKeyFinder z k l η₁ ωsq γ₀ η
    KEM.Serves stop k x (DSA.keyText k l η₁ ωsq γ₀ η) ∧
      DSA.KeyRecoveryInFamily k l η₁ x.prog x.steps (2 ^ 30) k' x.K x.d x.c := by named

/-- AUXILIARY. Signing keys, in the families, `n ≥ 2^30`. -/
theorem signingKeysInFamilies_over (hs : Certifies.By stop z) [Sampler.Supplier] {T} (paper : Budgeted stop T) :
    @ModuleLattices.End.SigningKeysInFamilies _ (settings T) _ fun k => (signingKeyProgramOver z k).quasi := by
  have h := signingKeyFinder_spec hs
  unfold signingKeyProgramOver
  generalize signingKeyFinder z = x at h ⊢
  dsimp only [ModuleLattices.End.SigningKeysInFamilies, QuasiProg.quasi]
  obtain ⟨t₄, h₄⟩ := h _ _ _ _ _ _ _ _ _ meets_dsa44 (by decide)
  obtain ⟨t₆, h₆⟩ := h _ _ _ _ _ _ _ _ _ meets_dsa65 le_rfl
  obtain ⟨t₈, h₈⟩ := h _ _ _ _ _ _ _ _ _ meets_dsa87 (by decide)
  exact ⟨⟨h₄, h₆, h₈⟩, t₄.familyText paper, t₆.familyText paper, t₈.familyText paper⟩

end QL.DSA

#named
