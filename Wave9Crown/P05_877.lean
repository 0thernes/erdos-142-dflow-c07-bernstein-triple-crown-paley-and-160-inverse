-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.PaleyChunks.P877_H
import Wave9Crown.PaleyChunks.P877_C0
import Wave9Crown.PaleyChunks.P877_C1
import Wave9Crown.PaleyChunks.P877_C2
import Wave9Crown.PaleyChunks.P877_C3

/-! Pure-kernel Paley-Sarkozy exact closure for p = 877 (73rd prime; alpha(P_877) = 13; alpha(P_877) = 13). -/

namespace Wave9Crown.P05Paley

theorem exact_sarkozy_877 :
    (IsSqDiffFree 877 paleyW877 ∧ paleyW877.length = 13) ∧
    (∀ A : List Nat, IsSqDiffFree 877 A → A.length ≤ 13) := by
  refine exact_sarkozy_of_chunks head_877 (fun v hv => ?_) tail_877
  by_cases h0 : v < 19
  · exact ⟨0, 19, by omega, h0, chunk_877_0⟩
  ·
    by_cases h1 : v < 54
    · exact ⟨19, 54, by omega, h1, chunk_877_1⟩
    ·
      by_cases h2 : v < 107
      · exact ⟨54, 107, by omega, h2, chunk_877_2⟩
      ·
        exact ⟨107, 375, by omega, hv, chunk_877_3⟩

end Wave9Crown.P05Paley
