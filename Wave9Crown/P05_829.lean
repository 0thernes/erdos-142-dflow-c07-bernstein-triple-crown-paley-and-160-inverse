-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.PaleyChunks.P829_H
import Wave9Crown.PaleyChunks.P829_C0
import Wave9Crown.PaleyChunks.P829_C1
import Wave9Crown.PaleyChunks.P829_C2
import Wave9Crown.PaleyChunks.P829_C3
import Wave9Crown.PaleyChunks.P829_C4
import Wave9Crown.PaleyChunks.P829_C5
import Wave9Crown.PaleyChunks.P829_C6
import Wave9Crown.PaleyChunks.P829_C7
import Wave9Crown.PaleyChunks.P829_C8
import Wave9Crown.PaleyChunks.P829_C9
import Wave9Crown.PaleyChunks.P829_C10

/-! Pure-kernel Paley-Sarkozy exact closure for p = 829 (70th prime; alpha(P_829) = 11). -/

namespace Wave9Crown.P05Paley

theorem exact_sarkozy_829 :
    (IsSqDiffFree 829 paleyW829 ∧ paleyW829.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 829 A → A.length ≤ 11) := by
  refine exact_sarkozy_of_chunks head_829 (fun v hv => ?_) tail_829
  by_cases h0 : v < 10
  · exact ⟨0, 10, by omega, h0, chunk_829_0⟩
  ·
    by_cases h1 : v < 24
    · exact ⟨10, 24, by omega, h1, chunk_829_1⟩
    ·
      by_cases h2 : v < 28
      · exact ⟨24, 28, by omega, h2, chunk_829_2⟩
      ·
        by_cases h3 : v < 31
        · exact ⟨28, 31, by omega, h3, chunk_829_3⟩
        ·
          by_cases h4 : v < 34
          · exact ⟨31, 34, by omega, h4, chunk_829_4⟩
          ·
            by_cases h5 : v < 78
            · exact ⟨34, 78, by omega, h5, chunk_829_5⟩
            ·
              by_cases h6 : v < 89
              · exact ⟨78, 89, by omega, h6, chunk_829_6⟩
              ·
                by_cases h7 : v < 95
                · exact ⟨89, 95, by omega, h7, chunk_829_7⟩
                ·
                  by_cases h8 : v < 107
                  · exact ⟨95, 107, by omega, h8, chunk_829_8⟩
                  ·
                    by_cases h9 : v < 138
                    · exact ⟨107, 138, by omega, h9, chunk_829_9⟩
                    ·
                      exact ⟨138, 374, by omega, hv, chunk_829_10⟩

end Wave9Crown.P05Paley
