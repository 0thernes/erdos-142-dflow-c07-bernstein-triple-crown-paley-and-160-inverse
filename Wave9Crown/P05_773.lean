-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.PaleyChunks.P773_H
import Wave9Crown.PaleyChunks.P773_C0
import Wave9Crown.PaleyChunks.P773_C1
import Wave9Crown.PaleyChunks.P773_C2
import Wave9Crown.PaleyChunks.P773_C3

/-! Pure-kernel Paley-Sarkozy exact closure for p = 773 (66th prime; alpha(P_773) = 11). -/

namespace Wave9Crown.P05Paley

theorem exact_sarkozy_773 :
    (IsSqDiffFree 773 paleyW773 ∧ paleyW773.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 773 A → A.length ≤ 11) := by
  refine exact_sarkozy_of_chunks head_773 (fun v hv => ?_) tail_773
  by_cases h0 : v < 30
  · exact ⟨0, 30, by omega, h0, chunk_773_0⟩
  ·
    by_cases h1 : v < 50
    · exact ⟨30, 50, by omega, h1, chunk_773_1⟩
    ·
      by_cases h2 : v < 114
      · exact ⟨50, 114, by omega, h2, chunk_773_2⟩
      ·
        exact ⟨114, 337, by omega, hv, chunk_773_3⟩

end Wave9Crown.P05Paley
