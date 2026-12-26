-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.PaleyChunks.P853_H

namespace Wave9Crown.P05Paley

theorem chunk_853_2 : checkChunk 853 2 11 99 355 mask853 listV853 = true := by decide +kernel

end Wave9Crown.P05Paley
