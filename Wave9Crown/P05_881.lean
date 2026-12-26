-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.PaleyChunks.P881_H
import Wave9Crown.PaleyChunks.P881_C0
import Wave9Crown.PaleyChunks.P881_C1
import Wave9Crown.PaleyChunks.P881_C2
import Wave9Crown.PaleyChunks.P881_C3
import Wave9Crown.PaleyChunks.P881_C4
import Wave9Crown.PaleyChunks.P881_C5
import Wave9Crown.PaleyChunks.P881_C6
import Wave9Crown.PaleyChunks.P881_C7
import Wave9Crown.PaleyChunks.P881_C8
import Wave9Crown.PaleyChunks.P881_C9
import Wave9Crown.PaleyChunks.P881_C10
import Wave9Crown.PaleyChunks.P881_C11
import Wave9Crown.PaleyChunks.P881_C12
import Wave9Crown.PaleyChunks.P881_C13

/-! Pure-kernel Paley-Sarkozy exact closure for p = 881 (74th prime; alpha(P_881) = 11). -/

namespace Wave9Crown.P05Paley

theorem exact_sarkozy_881 :
    (IsSqDiffFree 881 paleyW881 ∧ paleyW881.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 881 A → A.length ≤ 11) := by
  refine exact_sarkozy_of_chunks head_881 (fun v hv => ?_) tail_881
  by_cases h0 : v < 15
  · exact ⟨0, 15, by omega, h0, chunk_881_0⟩
  ·
    by_cases h1 : v < 17
    · exact ⟨15, 17, by omega, h1, chunk_881_1⟩
    ·
      by_cases h2 : v < 27
      · exact ⟨17, 27, by omega, h2, chunk_881_2⟩
      ·
        by_cases h3 : v < 31
        · exact ⟨27, 31, by omega, h3, chunk_881_3⟩
        ·
          by_cases h4 : v < 33
          · exact ⟨31, 33, by omega, h4, chunk_881_4⟩
          ·
            by_cases h5 : v < 56
            · exact ⟨33, 56, by omega, h5, chunk_881_5⟩
            ·
              by_cases h6 : v < 59
              · exact ⟨56, 59, by omega, h6, chunk_881_6⟩
              ·
                by_cases h7 : v < 62
                · exact ⟨59, 62, by omega, h7, chunk_881_7⟩
                ·
                  by_cases h8 : v < 78
                  · exact ⟨62, 78, by omega, h8, chunk_881_8⟩
                  ·
                    by_cases h9 : v < 114
                    · exact ⟨78, 114, by omega, h9, chunk_881_9⟩
                    ·
                      by_cases h10 : v < 116
                      · exact ⟨114, 116, by omega, h10, chunk_881_10⟩
                      ·
                        by_cases h11 : v < 132
                        · exact ⟨116, 132, by omega, h11, chunk_881_11⟩
                        ·
                          by_cases h12 : v < 216
                          · exact ⟨132, 216, by omega, h12, chunk_881_12⟩
                          ·
                            exact ⟨216, 366, by omega, hv, chunk_881_13⟩

end Wave9Crown.P05Paley
