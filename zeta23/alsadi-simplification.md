# Zeta23 Simplification Report

## Summary

We measure all `.lean` files in `zeta23/` (excluding `.lake/` and `docbuild/`) between baseline `db8472e` (`main`) and current `HEAD` (`zeta23-simplify`).

**Verdict: The `zeta23` reduction is genuine proof simplification, not horizontal line packing.** Line-length-independent proof size dropped by **47.27% in Lean tokens** (`−641,846`) and **45.68% in non-whitespace code characters** (`−1,409,823`). Proof bindings (`have`/`let`/`obtain`/etc.) dropped by **65.75%** (`−15,031`), declarations dropped by **24.44%** (`−1,318`), scaffolding tokens dropped by **21.63%**, semicolons **decreased** by **19.35%**, and max line length **shrank** from `850` to `197` chars (`0` lines over `300` chars).

| Group | Metric | Baseline (`db8472e`) | Current (`HEAD`) | Change |
| --- | --- | ---: | ---: | ---: |
| **Primary (Real Proof Size)** | **Lean tokens (no comments)** | 1,357,871 | 716,025 | **−641,846 (−47.27%)** |
| **Primary (Real Proof Size)** | **Non-whitespace code chars** | 3,086,585 | 1,676,762 | **−1,409,823 (−45.68%)** |
| **Primary (Real Proof Size)** | Declarations (`lemma`/`def`/etc.) | 5,393 | 4,075 | **−1,318 (−24.44%)** |
| **Primary (Real Proof Size)** | Proof bindings (`have`/`let`/`obtain`/etc.) | 22,861 | 7,830 | **−15,031 (−65.75%)** |
| **Structure & Scaffolding** | `.lean` files | 326 | 277 | −49 (−15.03%) |
| **Structure & Scaffolding** | `import` lines | 1,133 | 798 | −335 (−29.57%) |
| **Structure & Scaffolding** | Scaffolding lines (`import`/`open`/`variable`/`section`/`end`) | 3,903 | 3,053 | −850 (−21.78%) |
| **Structure & Scaffolding** | Scaffolding tokens | 18,772 | 14,712 | −4,060 (−21.63%) |
| **Line Counts** | Source LoC (no blanks, no comments) | 80,949 | 36,414 | **−44,535 (−55.02%)** |
| **Line Counts** | Raw lines (all lines) | 103,032 | 52,265 | **−50,767 (−49.27%)** |
| **Anti-Packing Guardrails** | Semicolons (`;`) | 4,750 | 3,831 | **−919 (−19.35%)** |
| **Anti-Packing Guardrails** | Mean line length | 47.4 chars | 56.9 chars | +20.07% |
| **Anti-Packing Guardrails** | 90th / 99th percentile line length | 83 / 102 chars | 92 / 116 chars | +9 / +14 chars |
| **Anti-Packing Guardrails** | Max line length | 850 chars | 197 chars | **−653 (−76.82%)** |
| **Anti-Packing Guardrails** | Lines > 120 chars | 100 | 247 | +147 (0.68% of lines) |
| **Anti-Packing Guardrails** | Lines > 300 chars | 2 | 0 | **−2 (−100.00%)** |

From baseline to current, we removed **641,846 Lean tokens (47.27%)**, **1,409,823 non-whitespace code chars (45.68%)**, **44,535 Code LOC (55.02%)**, and **50,767 total lines (49.27%)**, while eliminating all 14 `set_option maxHeartbeats` overrides (`0` remaining) and all 26 structural record overlaps (`<struct-overlaps pairs="0">`).

All three headline theorem groups stay complete, with no new `sorry` and no new axioms (`[propext, Classical.choice, Quot.sound]`, plus `[propext]` / axiom-free on the `LawN256` kernel checks):

1. `Solution.lean`: 17 Palomar theorems.
2. `Solution/XiPrime.lean`: 6 XiPrime theorems.
3. `Zeta23/PairCeiling/`: 11 PairCeiling theorems.

---

## Where the Savings Came From

From baseline to current, the net **44,535 Code LOC** reduction splits into three parts:

| Category | Files | Code LOC change | Total lines change |
| --- | ---: | ---: | ---: |
| Deleted files | 58 | -13,297 | -16,713 |
| Kept files (net) | 268 | -33,482 | -37,087 |
| Added shared / split files | 9 | +2,244 | +3,033 |
| **Net total saved** | **-49** | **-44,535** | **-50,767** |

---

## Deleted Files (58 files, 13,297 Code LOC saved)

We deleted files that no headline theorem used, or files replaced by a shared module.

| Deleted file or folder | Files | Code LOC saved | Total lines saved | Reason |
| --- | ---: | ---: | ---: | --- |
| `Zeta23/XiPrime/Hardy/` | 22 | 4,830 | 6,228 | Unused Hardy-Z development |
| `Zeta23/FromPNTPlus/MediumPNT.lean` | 1 | 3,334 | 3,731 | Unused upstream file |
| `Zeta23/FromPNTPlus/MellinCalculus.lean` | 1 | 943 | 1,048 | Unused upstream file |
| `Zeta23/ThmD/PsiC.lean` | 1 | 503 | 573 | Merged into `Zeta23/Taper/PsiC.lean` |
| `Zeta23/XiPrime/QuarticWindow/ModWindow.lean` | 1 | 411 | 503 | Promoted to `Zeta23/ThmD/ModWindow.lean` |
| `Zeta23/XiPrime/Transfer/W.lean`, `InputsW.lean` | 2 | 320 | 411 | Unused transfer variants |
| `Zeta23/FromPNTPlus/Sobolev.lean` | 1 | 282 | 371 | Unused after PNT+ trim |
| Remaining 29 deleted files | 29 | 2,674 | 3,848 | Unused helpers, `TightMult`, `CertificateC3`, `PPOffDiag`, empty `Log/Basic.lean` shim, and collapsed interface/glue wrappers (`TracesBoundsE`, `ThmE/TracesHypChi`, `ThmDE/{TracesHyp,Endgame}`, etc.) |
| **Total deleted** | **58** | **13,297** | **16,713** | |

---

## Top Shrunk Files (268 kept files, 33,482 net Code LOC saved)

| File | Before (Code LOC) | Now (Code LOC) | Code LOC saved | How it shrank |
| --- | ---: | ---: | ---: | --- |
| `Zeta23/FromPNTPlus/ZetaBounds.lean` | 2,694 | 411 | 2,283 | Kept only declarations used by `Zeta23` and tightened proofs |
| `Zeta23/ThmD/Window.lean` | 1,629 | 214 | 1,415 | Replaced custom proofs with shared `ThmD/ModWindow.lean` |
| `Zeta23/ThmE/PrimeSideChi.lean` | 1,333 | 154 | 1,179 | Reused shared `PrimeSideA` / `PrimeSideB` / `PPKernel` machinery |
| `Zeta23/Assembly.lean` | 1,178 | 1 | 1,177 | Split into `Assembly/{Endgame,Growth,Matrix,Windows}.lean` |
| `Zeta23/FromPNTPlus/ResidueCalcOnRectangles.lean` | 984 | 155 | 829 | Kept only declarations used by `Zeta23` |
| `Zeta23/ThmE/PPChi.lean` | 873 | 63 | 810 | Shared prime-pair kernel in `PrimeSideB/PPKernel.lean` |
| `Zeta23/WeilEF/Effective.lean` | 844 | 52 | 792 | Removed unused declarations |
| `Zeta23/XiPrime/ExplicitFormula/TestWeight.lean` | 903 | 299 | 604 | Removed unused declarations and tightened bounds |
| `Zeta23/Taper/Decay.lean` | 836 | 250 | 586 | Called shared `Taper/PsiC.lean` |
| `Zeta23/XiPrime/ExplicitFormula/ZeroFree.lean` | 1,237 | 661 | 576 | Compacted contour, digamma, and reflection-sum proofs |
| `Zeta23/Chebyshev.lean` | 1,054 | 499 | 555 | Tightened Abel-summation and prime-sum estimates |
| `Zeta23/PrimeSideA/EndsE1.lean` | 767 | 336 | 431 | Collapsed endpoint integral and majorant chains |
| Remaining 256 kept files (net) | — | — | 22,245 | Shared engines, dead-declaration pruning, and proof compression across `PrimeSideA/B`, `XiPrime`, `ThmD`, `ThmE`, `WeilEF`, `RvM`, `Taper`, `GammaFacts`, `MV`, `LinAlg`, and `PairCeiling` |
| **Total kept files (net)** | | | **33,482** | |

---

## Added Shared and Split Files (9 files, +2,244 Code LOC)

To replace duplicated proofs, we added 9 shared or split files:

| Added file | Code LOC | Purpose |
| --- | ---: | --- |
| `Zeta23/Assembly/{Endgame,Growth,Matrix,Windows}.lean` (4 files) | +815 | Split `Assembly.lean` and unified `c`-generic matrix and endgame proofs |
| `Zeta23/ThmD/ModWindow.lean` | +470 | Shared modulated-window engine for `ThmD` and `XiPrime/QuarticWindow` |
| `Zeta23/RvM/Generic.lean` | +358 | Shared zero-counting and Riemann–von Mangoldt engine for ζ, χ, and ξ′ |
| `Zeta23/WeilEF/GenericEF.lean` | +267 | Shared contour, horizontal-vanishing, and full-line explicit-formula engine for ζ, χ, and ξ′ |
| `Zeta23/Taper/PsiC.lean` | +248 | Shared taper decay engine for `Taper/Decay.lean` and `ThmD` |
| `Zeta23/Analytic/BacklundInduction.lean` | +86 | Shared Backlund induction helper for `RvM` and `ThmE` |
| **Total added** | **+2,244** | |

---

## What We Merged, Generalized, and Simplified

1. **Modulated windows (`ThmD/ModWindow.lean`, `ThmD/WindowCore.lean`, `Taper/PsiC.lean`)**:
   Combined the `phiD` window (`ThmD/Window.lean`) and the quartic window (`XiPrime/QuarticWindow/Moments.lean`) onto one `ModFactor` engine, unified `v` and `v²` Fourier bounds under `RealWindow`, and merged repeated `psi` decay proofs into `Taper/PsiC.lean`.
2. **Zero counting, Landau bounds, and explicit-formula engines (`RvM/Generic.lean`, `WeilEF/GenericEF.lean`, `WeilEF/Landau.lean`, `WeilEF/GoodHeights.lean`, `Defs/Counting.lean`)**:
   Replaced parallel zero-counting, Gamma-side, and Riemann–von Mangoldt proofs across `RvM/`, `ThmE/`, and `XiPrime/ZeroCount/` with `DiscCountData` and `rvM_main_scaled`, unified Landau partial-fraction and good-heights proofs under `TwoLineLandauData`, and consolidated structural records (`ZeroSeam`, `TracesBoundsG`, `GammaFacts*`, `ConcreteDSetup*`, `Gevrey*`) to zero struct overlaps.
3. **Assembly, certificates, and endgames (`Assembly/{Matrix,Certificate,Endgame,Growth,Windows}.lean`, `ThmD/`, `ThmE/`, `ThmDE/`, `XiPrime/Assembly.lean`)**:
   Unified the `c = 2` (simple zeros) and `c = 3` (distinct zeros) perturbation, moment, certificate, and endgame proofs into `c`-generic lemmas, and removed redundant wrappers.
4. **Prime-pair kernels and explicit-formula helpers (`PrimeSideB/PPKernel.lean`, `Analytic/RectangleLogDeriv.lean`)**:
   Generalized the prime-pair kernel across `PrimeSideB`, `ThmE/PPChi.lean`, and `XiPrime/PrimeSide/PP.lean`, and shared contour-rectangle and Backlund helpers across ζ, χ, and ξ′.
5. **Unused code removal & proof compression (Phases 1–3, Waves 1–13)**:
   Deleted unused upstream and internal modules (`XiPrime/Hardy/`, `MediumPNT.lean`, `MellinCalculus.lean`, `Sobolev.lean`, and 30+ dead/wrapper files), pruned unreachable declarations from `FromPNTPlus/` and internal subsystems, and compressed proof bodies across `XiPrime/`, `PrimeSideA/B/`, `ThmD/`, `ThmE/`, `WeilEF/`, `RvM/`, `Taper/`, `GammaFacts/`, `MV/`, `LinAlg/`, and `PairCeiling/` while reducing `set_option maxHeartbeats` from 14 to `0`.

---

## Verification

- **Full 3-cone build:** `lake build Solution Solution.XiPrime Zeta23.PairCeiling.Signed` passes cleanly (`8,968` jobs).
- **Axiom audits:** `scripts/PrintAxioms.lean`, `scripts/PrintAxioms/XiPrime.lean`, and `scripts/PrintAxioms/PairCeiling.lean` all report strictly `[propext, Classical.choice, Quot.sound]` (plus `[propext]` / no axioms on `LawN256` kernel checks) with `0` `sorryAx`.
- **Trusted files:** `Challenge.lean`, `ChallengeDeps.lean`, `Challenge/XiPrime.lean`, `ChallengeDeps/XiPrime.lean`, `comparator.json`, and `comparator-xiprime.json` are untouched (`0` diff vs. `main`).
- **Structural health:** `set_option maxHeartbeats = 0`, `ripwire --lint --lint-select=lean-` on `Zeta23/` reports `0` findings, `<struct-overlaps pairs="0">`, and `ripwire --dmm=main..HEAD` shows body volume reduced from `59,805` to `22,621` (`-62.2%`, `size = 0.894`).
