-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.PaleyChunks.P821_H
import Wave9Crown.PaleyChunks.P821_C0
import Wave9Crown.PaleyChunks.P821_C1
import Wave9Crown.PaleyChunks.P821_C2
import Wave9Crown.PaleyChunks.P821_C3
import Wave9Crown.PaleyChunks.P821_C4

/-! Pure-kernel Paley-Sarkozy exact closure for p = 821 (69th prime; alpha(P_821) = 12 (second pure-kernel 12); alpha(P_821) = 12). -/

namespace Wave9Crown.P05Paley

theorem exact_sarkozy_821 :
    (IsSqDiffFree 821 paleyW821 ∧ paleyW821.length = 12) ∧
    (∀ A : List Nat, IsSqDiffFree 821 A → A.length ≤ 12) := by
  refine exact_sarkozy_of_chunks head_821 (fun v hv => ?_) tail_821
  by_cases h0 : v < 14
  · exact ⟨0, 14, by omega, h0, chunk_821_0⟩
  ·
    by_cases h1 : v < 48
    · exact ⟨14, 48, by omega, h1, chunk_821_1⟩
    ·
      by_cases h2 : v < 60
      · exact ⟨48, 60, by omega, h2, chunk_821_2⟩
      ·
        by_cases h3 : v < 107
        · exact ⟨60, 107, by omega, h3, chunk_821_3⟩
        ·
          exact ⟨107, 342, by omega, hv, chunk_821_4⟩

end Wave9Crown.P05Paley
