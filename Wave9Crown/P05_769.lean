-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.PaleyChunks.P769_H
import Wave9Crown.PaleyChunks.P769_C0
import Wave9Crown.PaleyChunks.P769_C1
import Wave9Crown.PaleyChunks.P769_C2
import Wave9Crown.PaleyChunks.P769_C3
import Wave9Crown.PaleyChunks.P769_C4
import Wave9Crown.PaleyChunks.P769_C5
import Wave9Crown.PaleyChunks.P769_C6

/-! Pure-kernel Paley-Sarkozy exact closure for p = 769 (65th prime; alpha(P_769) = 11). -/

namespace Wave9Crown.P05Paley

theorem exact_sarkozy_769 :
    (IsSqDiffFree 769 paleyW769 ∧ paleyW769.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 769 A → A.length ≤ 11) := by
  refine exact_sarkozy_of_chunks head_769 (fun v hv => ?_) tail_769
  by_cases h0 : v < 28
  · exact ⟨0, 28, by omega, h0, chunk_769_0⟩
  ·
    by_cases h1 : v < 35
    · exact ⟨28, 35, by omega, h1, chunk_769_1⟩
    ·
      by_cases h2 : v < 53
      · exact ⟨35, 53, by omega, h2, chunk_769_2⟩
      ·
        by_cases h3 : v < 65
        · exact ⟨53, 65, by omega, h3, chunk_769_3⟩
        ·
          by_cases h4 : v < 78
          · exact ⟨65, 78, by omega, h4, chunk_769_4⟩
          ·
            by_cases h5 : v < 116
            · exact ⟨78, 116, by omega, h5, chunk_769_5⟩
            ·
              exact ⟨116, 312, by omega, hv, chunk_769_6⟩

end Wave9Crown.P05Paley
