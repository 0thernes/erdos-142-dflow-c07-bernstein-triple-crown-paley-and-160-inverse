-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.PaleyChunks.P761_H
import Wave9Crown.PaleyChunks.P761_C0
import Wave9Crown.PaleyChunks.P761_C1
import Wave9Crown.PaleyChunks.P761_C2
import Wave9Crown.PaleyChunks.P761_C3

/-! Pure-kernel Paley-Sarkozy exact closure for p = 761 (64th prime; alpha(P_761) = 11). -/

namespace Wave9Crown.P05Paley

theorem exact_sarkozy_761 :
    (IsSqDiffFree 761 paleyW761 ∧ paleyW761.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 761 A → A.length ≤ 11) := by
  refine exact_sarkozy_of_chunks head_761 (fun v hv => ?_) tail_761
  by_cases h0 : v < 27
  · exact ⟨0, 27, by omega, h0, chunk_761_0⟩
  ·
    by_cases h1 : v < 56
    · exact ⟨27, 56, by omega, h1, chunk_761_1⟩
    ·
      by_cases h2 : v < 106
      · exact ⟨56, 106, by omega, h2, chunk_761_2⟩
      ·
        exact ⟨106, 303, by omega, hv, chunk_761_3⟩

end Wave9Crown.P05Paley
