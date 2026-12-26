-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.P05_PaleyCore

/-! Pure-kernel Paley-Sarkozy exact closure for p = 853 (71st prime; breaks p = 850 and first pure-kernel 13; alpha(P_853) = 13). -/

namespace Wave9Crown.P05Paley

def paleyW853 : List Nat := [0, 2, 15, 17, 112, 114, 127, 132, 457, 465, 517, 525, 554]

private theorem paley_853_chk : checkSym 853 333 2 13 paleyW853 = true := by decide +kernel

theorem exact_sarkozy_853 :
    (IsSqDiffFree 853 paleyW853 ∧ paleyW853.length = 13) ∧
    (∀ A : List Nat, IsSqDiffFree 853 A → A.length ≤ 13) :=
  exact_sarkozy_of_sym paley_853_chk

end Wave9Crown.P05Paley
