/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Cases
public import PaperDetails.P01.PartFive
public import PaperDetails.P01.PartFour
public import PaperDetails.P01.PartThree

/-! # Paper 1, details: steps of the proofs, remarks, side sentences and written constructions

The main theorems are in `PaperDefs/P01`, whose conventions hold here. The statements stand in the files below; the
other files of `P01/` hold their definitions and constructions.
* `PartOne`: 2.1, 2.3, 3.5, 3.8, 4.11 (Algorithm 4.10), 5.2, 6.3, 7.3 to 7.5, the iterative step of Section 1.4.
* `PartTwo`: 9.2, 9.11, 10.7, 10.8, 11.11, 11.14 (Construction 11.13), 11.15, 11.17, 12.7, 12.10, 12.13, 13.2, 13.6,
  13.8, the parameter families of Sections 9.6 and 12.5 with Table 12.1; detailed forms of 9.9, 10.1, 12.2, 13.5 (a),
  24.8, B (a), C, D (b), the text on NTRU lattices and `Abstract_moduleSIS`.
* `PartThree`: 15.12, 16.6, 17.16 (Approx, with most of D.4), 20.16, 21.2, 21.14, 22.4 (the improvement procedure),
  23.5, 24.5, the example of 24.10, 25.1 (a) over the real places, and the two definitions of the terms of the canonical
  filtration.
* `PartFour`: the text on widths after 26.1, with the second clause of 1.6 (b); the circuits of 26.1 (b) and 38.3 (c)
  in detail; 26.4, the row on ideals of Table 1 and the texts on ideals, with 11.5 (b).
* `PartFive`: 32.16, 33.2, 33.7, 34.3, 35.3, 36.3, 36.5 (Construction 36.4), 37.13, 37.14, 38.1, 38.2, 39.3, 39.6, 41.3,
  41.6, 42.2, 42.6 (b), A.1; the conjectures, families and side sentences of Section 31.4; the detailed forms of
  `Abstract_barnesWall` and `Abstract_moduleIsometries`.
* `Cases`: vectors of norm one and unimodular summands from short dual vectors, with numbers of fixed width.

Together with `PaperDefs/P01`, these files state every theorem of the paper.
Differences from the print: `docs/departures.md`. -/
