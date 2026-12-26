-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.PaleyChunks.P857_H
import Wave9Crown.PaleyChunks.P857_C0
import Wave9Crown.PaleyChunks.P857_C1
import Wave9Crown.PaleyChunks.P857_C2

/-! Pure-kernel Paley-Sarkozy exact closure for p = 857 (72nd prime; alpha(P_857) = 13; alpha(P_857) = 13). -/

namespace Wave9Crown.P05Paley

theorem exact_sarkozy_857 :
    (IsSqDiffFree 857 paleyW857 ∧ paleyW857.length = 13) ∧
    (∀ A : List Nat, IsSqDiffFree 857 A → A.length ≤ 13) := by
  refine exact_sarkozy_of_chunks head_857 (fun v hv => ?_) tail_857
  by_cases h0 : v < 37
  · exact ⟨0, 37, by omega, h0, chunk_857_0⟩
  ·
    by_cases h1 : v < 94
    · exact ⟨37, 94, by omega, h1, chunk_857_1⟩
    ·
      exact ⟨94, 352, by omega, hv, chunk_857_2⟩

end Wave9Crown.P05Paley
