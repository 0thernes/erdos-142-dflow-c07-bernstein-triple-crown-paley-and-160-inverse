-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.PaleyChunks.P797_H
import Wave9Crown.PaleyChunks.P797_C0
import Wave9Crown.PaleyChunks.P797_C1
import Wave9Crown.PaleyChunks.P797_C2
import Wave9Crown.PaleyChunks.P797_C3
import Wave9Crown.PaleyChunks.P797_C4
import Wave9Crown.PaleyChunks.P797_C5
import Wave9Crown.PaleyChunks.P797_C6
import Wave9Crown.PaleyChunks.P797_C7
import Wave9Crown.PaleyChunks.P797_C8
import Wave9Crown.PaleyChunks.P797_C9
import Wave9Crown.PaleyChunks.P797_C10
import Wave9Crown.PaleyChunks.P797_C11
import Wave9Crown.PaleyChunks.P797_C12
import Wave9Crown.PaleyChunks.P797_C13
import Wave9Crown.PaleyChunks.P797_C14
import Wave9Crown.PaleyChunks.P797_C15
import Wave9Crown.PaleyChunks.P797_C16
import Wave9Crown.PaleyChunks.P797_C17
import Wave9Crown.PaleyChunks.P797_C18
import Wave9Crown.PaleyChunks.P797_C19
import Wave9Crown.PaleyChunks.P797_C20
import Wave9Crown.PaleyChunks.P797_C21
import Wave9Crown.PaleyChunks.P797_C22
import Wave9Crown.PaleyChunks.P797_C23

/-! Pure-kernel Paley-Sarkozy exact closure for p = 797 (67th prime; sharp phase dip to 9; alpha(P_797) = 9). -/

namespace Wave9Crown.P05Paley

theorem exact_sarkozy_797 :
    (IsSqDiffFree 797 paleyW797 ∧ paleyW797.length = 9) ∧
    (∀ A : List Nat, IsSqDiffFree 797 A → A.length ≤ 9) := by
  refine exact_sarkozy_of_chunks head_797 (fun v hv => ?_) tail_797
  by_cases h0 : v < 7
  · exact ⟨0, 7, by omega, h0, chunk_797_0⟩
  ·
    by_cases h1 : v < 20
    · exact ⟨7, 20, by omega, h1, chunk_797_1⟩
    ·
      by_cases h2 : v < 22
      · exact ⟨20, 22, by omega, h2, chunk_797_2⟩
      ·
        by_cases h3 : v < 28
        · exact ⟨22, 28, by omega, h3, chunk_797_3⟩
        ·
          by_cases h4 : v < 29
          · exact ⟨28, 29, by omega, h4, chunk_797_4⟩
          ·
            by_cases h5 : v < 30
            · exact ⟨29, 30, by omega, h5, chunk_797_5⟩
            ·
              by_cases h6 : v < 31
              · exact ⟨30, 31, by omega, h6, chunk_797_6⟩
              ·
                by_cases h7 : v < 32
                · exact ⟨31, 32, by omega, h7, chunk_797_7⟩
                ·
                  by_cases h8 : v < 33
                  · exact ⟨32, 33, by omega, h8, chunk_797_8⟩
                  ·
                    by_cases h9 : v < 34
                    · exact ⟨33, 34, by omega, h9, chunk_797_9⟩
                    ·
                      by_cases h10 : v < 39
                      · exact ⟨34, 39, by omega, h10, chunk_797_10⟩
                      ·
                        by_cases h11 : v < 47
                        · exact ⟨39, 47, by omega, h11, chunk_797_11⟩
                        ·
                          by_cases h12 : v < 50
                          · exact ⟨47, 50, by omega, h12, chunk_797_12⟩
                          ·
                            by_cases h13 : v < 55
                            · exact ⟨50, 55, by omega, h13, chunk_797_13⟩
                            ·
                              by_cases h14 : v < 72
                              · exact ⟨55, 72, by omega, h14, chunk_797_14⟩
                              ·
                                by_cases h15 : v < 77
                                · exact ⟨72, 77, by omega, h15, chunk_797_15⟩
                                ·
                                  by_cases h16 : v < 82
                                  · exact ⟨77, 82, by omega, h16, chunk_797_16⟩
                                  ·
                                    by_cases h17 : v < 88
                                    · exact ⟨82, 88, by omega, h17, chunk_797_17⟩
                                    ·
                                      by_cases h18 : v < 116
                                      · exact ⟨88, 116, by omega, h18, chunk_797_18⟩
                                      ·
                                        by_cases h19 : v < 125
                                        · exact ⟨116, 125, by omega, h19, chunk_797_19⟩
                                        ·
                                          by_cases h20 : v < 138
                                          · exact ⟨125, 138, by omega, h20, chunk_797_20⟩
                                          ·
                                            by_cases h21 : v < 190
                                            · exact ⟨138, 190, by omega, h21, chunk_797_21⟩
                                            ·
                                              by_cases h22 : v < 262
                                              · exact ⟨190, 262, by omega, h22, chunk_797_22⟩
                                              ·
                                                exact ⟨262, 351, by omega, hv, chunk_797_23⟩

end Wave9Crown.P05Paley
