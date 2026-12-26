-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.PaleyChunks.P757_H
import Wave9Crown.PaleyChunks.P757_C0
import Wave9Crown.PaleyChunks.P757_C1
import Wave9Crown.PaleyChunks.P757_C2
import Wave9Crown.PaleyChunks.P757_C3

/-! Pure-kernel Paley-Sarkozy exact closure for p = 757 (63rd prime; breaks p = 750; alpha(P_757) = 11). -/

namespace Wave9Crown.P05Paley

theorem exact_sarkozy_757 :
    (IsSqDiffFree 757 paleyW757 ∧ paleyW757.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 757 A → A.length ≤ 11) := by
  refine exact_sarkozy_of_chunks head_757 (fun v hv => ?_) tail_757
  by_cases h0 : v < 31
  · exact ⟨0, 31, by omega, h0, chunk_757_0⟩
  ·
    by_cases h1 : v < 56
    · exact ⟨31, 56, by omega, h1, chunk_757_1⟩
    ·
      by_cases h2 : v < 124
      · exact ⟨56, 124, by omega, h2, chunk_757_2⟩
      ·
        exact ⟨124, 320, by omega, hv, chunk_757_3⟩

end Wave9Crown.P05Paley
