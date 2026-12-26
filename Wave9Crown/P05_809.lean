-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.PaleyChunks.P809_H
import Wave9Crown.PaleyChunks.P809_C0
import Wave9Crown.PaleyChunks.P809_C1
import Wave9Crown.PaleyChunks.P809_C2
import Wave9Crown.PaleyChunks.P809_C3
import Wave9Crown.PaleyChunks.P809_C4
import Wave9Crown.PaleyChunks.P809_C5

/-! Pure-kernel Paley-Sarkozy exact closure for p = 809 (68th prime; breaks p = 800; alpha(P_809) = 11). -/

namespace Wave9Crown.P05Paley

theorem exact_sarkozy_809 :
    (IsSqDiffFree 809 paleyW809 ∧ paleyW809.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 809 A → A.length ≤ 11) := by
  refine exact_sarkozy_of_chunks head_809 (fun v hv => ?_) tail_809
  by_cases h0 : v < 30
  · exact ⟨0, 30, by omega, h0, chunk_809_0⟩
  ·
    by_cases h1 : v < 42
    · exact ⟨30, 42, by omega, h1, chunk_809_1⟩
    ·
      by_cases h2 : v < 60
      · exact ⟨42, 60, by omega, h2, chunk_809_2⟩
      ·
        by_cases h3 : v < 99
        · exact ⟨60, 99, by omega, h3, chunk_809_3⟩
        ·
          by_cases h4 : v < 209
          · exact ⟨99, 209, by omega, h4, chunk_809_4⟩
          ·
            exact ⟨209, 336, by omega, hv, chunk_809_5⟩

end Wave9Crown.P05Paley
