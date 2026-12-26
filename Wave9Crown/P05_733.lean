-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.PaleyChunks.P733_H
import Wave9Crown.PaleyChunks.P733_C0
import Wave9Crown.PaleyChunks.P733_C1
import Wave9Crown.PaleyChunks.P733_C2
import Wave9Crown.PaleyChunks.P733_C3
import Wave9Crown.PaleyChunks.P733_C4
import Wave9Crown.PaleyChunks.P733_C5

/-! Pure-kernel Paley-Sarkozy exact closure for p = 733 (62nd consecutive 1 mod 4 prime; alpha(P_733) = 11). -/

namespace Wave9Crown.P05Paley

theorem exact_sarkozy_733 :
    (IsSqDiffFree 733 paleyW733 ∧ paleyW733.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 733 A → A.length ≤ 11) := by
  refine exact_sarkozy_of_chunks head_733 (fun v hv => ?_) tail_733
  by_cases h0 : v < 13
  · exact ⟨0, 13, by omega, h0, chunk_733_0⟩
  ·
    by_cases h1 : v < 23
    · exact ⟨13, 23, by omega, h1, chunk_733_1⟩
    ·
      by_cases h2 : v < 45
      · exact ⟨23, 45, by omega, h2, chunk_733_2⟩
      ·
        by_cases h3 : v < 71
        · exact ⟨45, 71, by omega, h3, chunk_733_3⟩
        ·
          by_cases h4 : v < 98
          · exact ⟨71, 98, by omega, h4, chunk_733_4⟩
          ·
            exact ⟨98, 320, by omega, hv, chunk_733_5⟩

end Wave9Crown.P05Paley
