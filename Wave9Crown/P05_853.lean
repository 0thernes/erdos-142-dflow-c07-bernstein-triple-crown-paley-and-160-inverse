-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.PaleyChunks.P853_H
import Wave9Crown.PaleyChunks.P853_C0
import Wave9Crown.PaleyChunks.P853_C1
import Wave9Crown.PaleyChunks.P853_C2

/-! Pure-kernel Paley-Sarkozy exact closure for p = 853 (71st prime; breaks p = 850 and first pure-kernel 13; alpha(P_853) = 13). -/

namespace Wave9Crown.P05Paley

theorem exact_sarkozy_853 :
    (IsSqDiffFree 853 paleyW853 ∧ paleyW853.length = 13) ∧
    (∀ A : List Nat, IsSqDiffFree 853 A → A.length ≤ 13) := by
  refine exact_sarkozy_of_chunks head_853 (fun v hv => ?_) tail_853
  by_cases h0 : v < 46
  · exact ⟨0, 46, by omega, h0, chunk_853_0⟩
  ·
    by_cases h1 : v < 99
    · exact ⟨46, 99, by omega, h1, chunk_853_1⟩
    ·
      exact ⟨99, 355, by omega, hv, chunk_853_2⟩

end Wave9Crown.P05Paley
