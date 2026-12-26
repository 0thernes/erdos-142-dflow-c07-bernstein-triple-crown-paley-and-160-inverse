# Wave-9 Sovereign Frontiers for Erdős Problem #142 (Zero-Mathlib Lean 4.36.0)

[![Wave-9 Crown CI](https://github.com/0thernes/erdos-142-dflow-c07-bernstein-triple-crown-paley-and-160-inverse/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/erdos-142-dflow-c07-bernstein-triple-crown-paley-and-160-inverse/actions/workflows/ci.yml)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--8168--9648-A6CE39.svg)](https://orcid.org/0009-0006-8168-9648)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0_Zero--Mathlib-2ea44f.svg)](lean-toolchain)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`)  
**ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · **Contact:** `0_0@0thernes.art`  
**Status:** Research preprint (**not peer reviewed**). AI-assisted formalization and mathematical exposition conducted under full human direction, audit, and machine-checked verification.

> **Honest Epistemic Boundary:** Erdős Problem #142 (`$10,000`), Erdős Problem #3, exact asymptotic constants `C_{4a}`, `C_{4b}`, `C_{4c}`, and exact asymptotics of Erdős #160 `h(N)` remain **OPEN WORLDWIDE** (`0 / 2,000` grand Mega-Atlas V2 open problems retired). All `REDUCTION_ONLY` bridges (`c07_six_premise_composition_reduction`) and scoped barriers (`half_rank_fiber_capacity_wall`) are explicitly marked in [CLAIMS.md](CLAIMS.md) and [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md).

---

## Six Zero-Overlap Verified Pillars (`C1`–`C12`, `79/79` Audited Declarations)

1. **Pillar 1 — Universal All-`k` `D`-Flow, Orbit-Direction Gate & Sharp Alteration (`Wave9Crown/P01_AllKDFlowAndAlterationGate.lean`):**
   - Exact all-`k` (`k ≥ 3`) periodic `D`-flow two-sided sandwich, padded-period embedding (`P = N + (k - 1) D`), block upper bound, and exact zero-float `QRat` dyadic harmonic envelope.
   - Abstract bijection and concrete `𝔽_p^m` orbit-direction sparsity gate (`D |E| < p^m - 1`).
   - Pure-`Nat` zero-probability-library proof of the exact two-regime all-`k` hypergraph alteration dichotomy: `(k - 1)^(k - 1) M^k ≤ k^k T |I|^(k - 1)` for `M ≤ k T` (specializing to `4 M^3 ≤ 27 T |I|^2` and `27 M^4 ≤ 256 T |I|^3`), and `M - T ≤ |I|` for `k T ≤ M` (paired with necessity countermodel `control_p1_alteration_regime_necessary`).
2. **Pillar 2 — `C07` Rational Bernstein Calculus, All-`n` Chord Trapezoid & 6-Premise Reduction (`Wave9Crown/P02_C07BernsteinChordAndMemoryEngine.lean`):**
   - All-degree exact rational (`QRat`, `den > 0`) Bernstein partition of unity, `[0, 1]` nonnegativity, control-point envelope, closed-form monomial conversion, and de Casteljau lower-bound lift.
   - Exact all-`n ≥ 1` `C07-E` parabola chord trapezoid theorem `c w^3 (n^2 - 1)/(6 n^2)` with exact integral defect `c w^3/(6 n^2)` and pointwise/midpoint defect `c w^2/(4 n^2)`.
   - `C07-M` 3-quadrant sign-disjoint memory reserve conservation and non-vacuous `REDUCTION_ONLY` 6-premise `C07` composition theorem (with 4 premise-necessity / fourth-quadrant countermodels).
3. **Pillar 3 — `4c` Tube-Volume Sub-2, All-`k` Rankin Weighted AM-GM & Scoped Barriers (`Wave9Crown/P03_FourCArchitectureBarriersAndRankinBudgets.lean`):**
   - Sharp sub-2 tube-volume threshold (`2 λ^2 > 1`) and exact `10^12` certification of `Don2026-4c4`.
   - Pure-`Nat` unweighted and weighted AM-GM (`W^W ∏ x_i^{w_i} ≤ (∑ w_i x_i)^W`) + all-`k` Rankin level-sum identity.
   - Explicitly scoped `𝔽_2^{2r} → 𝔽_2^r` single-fiber half-rank capacity wall (`λ = 1/2`), and base-`B ≥ 3` equal-score carry-contamination vs. proper sparse subfiber `{0, 1}` separation.
4. **Pillar 4 — `4a` Weight-Variance Amplification & Pure-Kernel `AG(1..6, 3)` World-Record Caps (`Wave9Crown/P04_TripleCrown4aWeightVarianceAndAGn3Caps.lean`):**
   - Universal Lagrange variance strict amplification `(∑ w)^2 < m ∑ w^2` and product-dimension lift (`d ≥ 1`).
   - Pure-kernel (`decide +kernel`, zero `native_decide`) verification of all six solved affine cap sets in `AG(n, 3)` (`n = 1..6`: sizes `2, 4, 9, 20, 45, 112`, constructing the `45`-cap via the ternary Golay `srg(243, 22, 1, 2)` Hoffman coclique and the `112`-cap via Hill's `56`-cap double), plus exact `c(1) ≤ 2`, `3^8 = 6561 = 2187 + 4374`, and December 26 merged `#1*` Triple Crown (`4a, 4b, 4c`) & `q215` `10^12` inequalities.
5. **Pillar 5 — 13 New Pure-Kernel Paley–Sárközy Primes (`733 ≤ p ≤ 881`) & Coprime CRT (`Wave9Crown/P05_*`, `Wave9Crown/PaleyChunks/`):**
   - Extends unbroken pure-kernel (`decide +kernel`, zero `native_decide`) Paley–Sárközy exact closures (`α(P_p) = ω(P_p)`) from 61 primes (`p ≤ 709`) to **74 consecutive primes (`p ≤ 881`)**, shattering `p = 750`, `p = 800`, and `p = 850`, certifying `α(P_821) = 12`, and certifying the **first three pure-kernel primes reaching `13`** (`p = 853, 857, 877`), plus exact `797 → 9` phase dip:
     - `733: 11`, `757: 11`, `761: 11`, `769: 11`, `773: 11`, `797: 9`, `809: 11`, `821: 12`, `829: 11`, `853: 13`, `857: 13`, `877: 13`, `881: 11`.
   - Universal coprime CRT square-difference-free product theorem (`Wave9Crown/P05dFourBSquarefreeCRTAndQ215.lean`).
6. **Pillar 6 — Erdős #160 Chromatic Inverse & All-`k` Lovász–Stein Greedy Peeling (`Wave9Crown/P06_Erdos160ChromaticInverseAndGreedyPeeling.lean`):**
   - Sharper prefix bridge `χ_3(⌊(2N + 1)/3⌋) ≤ h(N)` and same-scale reflection bridge `χ_3(N) ≤ 2 h(N)`.
   - Universal all-`k`, all-`N` pigeonhole lower bound `N ≤ c r_k(N)` and Lovász–Stein greedy cyclic-translate coloring bound `((k - 1) N + 1 - |A|)^t N < ((k - 1) N + 1)^t → χ_k(N) ≤ t`.
   - Exact `AABB / ABAB / ABBA` characterization and strict finite separations at `N = 4` (`0011`) and `N = 13`.

---

## Verification & Reproducibility

- **Toolchain:** Pinned `leanprover/lean4:v4.36.0` (**zero Mathlib**, `autoImplicit = false`, `warningAsError = true`), `138` Lean files (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms).
- **Independent Audits:**
  - `lake build Wave9Crown Challenge Solution VerifyAxioms`
  - `lake env leanchecker --fresh Wave9Crown.NonVacuityAndControls`, `lake env leanchecker --fresh Wave9Crown.P05_PaleyChunk`, per-prime `lake env leanchecker --fresh Wave9Crown.P05_<p>` across all 13 primes in 15-job parallel Ubuntu CI, plus `lake env leanchecker` on assembled `Wave9Crown`, `Challenge`, `Solution`, and `VerifyAxioms`.
  - `python3 scripts/verify_wave9_crown.py` — AST-audited zero-float, zero-`ast.Div` Python oracle across all 6 pillars + live Lean 4.36.0 negative kernel tamper rejection (`TamperFalse` and `TamperSorry`).
  - `python3 scripts/check_readme_axioms.py` — byte-for-byte parity between live `VerifyAxioms.lean` output, `audit_artifacts/verify_axioms_output.txt`, and this README.
  - `sha256sum -c CHECKSUMS.sha256` — cryptographic integrity over all tracked source, paper, dist, and audit files.
- **Monograph & arXiv Package:**
  - Frozen 6-page 0-warning AMS-LaTeX PDF: [`dist/Donahue_2026_erdos142_wave9_dflow_c07_bernstein_paley881_160_inverse.pdf`](dist/Donahue_2026_erdos142_wave9_dflow_c07_bernstein_paley881_160_inverse.pdf)
  - Clean-room verified arXiv source tarball: [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)

---

## Verbatim `#print axioms` Audit (`79/79` Declarations Strictly Standard; `10` Zero-Axiom, `37` Choice-Free)

<!-- VERIFY_AXIOMS_START -->
```text
'Solution.solve_C1' depends on axioms: [propext, Quot.sound]
'Solution.solve_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C3' depends on axioms: [propext, Quot.sound]
'Solution.solve_C4' depends on axioms: [propext, Quot.sound]
'Solution.solve_C5' depends on axioms: [propext, Quot.sound]
'Solution.solve_C6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C7' depends on axioms: [propext, Quot.sound]
'Solution.solve_C8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C10' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.dflow_all_k_lower_periodic' depends on axioms: [propext, Quot.sound]
'Wave9Crown.dflow_all_k_padded_period_embedding' depends on axioms: [propext, Quot.sound]
'Wave9Crown.dflow_all_k_block_upper' depends on axioms: [propext, Quot.sound]
'Wave9Crown.dyadic_block_harmonic_sandwich' depends on axioms: [propext, Quot.sound]
'Wave9Crown.dflow_all_k_dyadic_reciprocal_envelope' depends on axioms: [propext, Quot.sound]
'Wave9Crown.dflow_all_k_orbit_direction_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.fp_pow_orbit_direction_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.discrete_alteration_exists_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.all_k_alteration_closed_form_bound' depends on axioms: [propext, Quot.sound]
'Wave9Crown.all_k_hypergraph_alteration_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.dflow_k3_alteration_exact_27_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.dflow_k4_alteration_exact_256_27' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.bernstein_partition_of_unity' depends on axioms: [propext, Quot.sound]
'Wave9Crown.bernstein_nonneg_unit_interval' depends on axioms: [propext, Quot.sound]
'Wave9Crown.bernstein_min_max_envelope' depends on axioms: [propext, Quot.sound]
'Wave9Crown.bernstein_monomial_conversion' depends on axioms: [propext, Quot.sound]
'Wave9Crown.deCasteljau_step_raises_min' depends on axioms: [propext, Quot.sound]
'Wave9Crown.c07_parabola_trapezoid_exact' depends on axioms: [propext, Quot.sound]
'Wave9Crown.c07_parabola_chord_pointwise_and_midpoint' depends on axioms: [propext, Quot.sound]
'Wave9Crown.c07m_three_quadrant_reserve_conservation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.c07_six_premise_composition_reduction' depends on axioms: [propext, Quot.sound]
'Wave9Crown.tube_volume_sub2_iff' depends on axioms: [propext]
'Wave9Crown.four_c_vs_sub2_exact_gap' does not depend on any axioms
'Wave9Crown.amgm_unweighted_nat' depends on axioms: [propext, Quot.sound]
'Wave9Crown.weighted_amgm_nat' depends on axioms: [propext, Quot.sound]
'Wave9Crown.rankin_all_k_digit_loss_frontier' depends on axioms: [propext, Quot.sound]
'Wave9Crown.half_rank_fiber_capacity_wall' depends on axioms: [propext, Quot.sound]
'Wave9Crown.equal_score_carry_contamination_vs_sparse_subfiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Crown.weight_variance_strict_amplification' depends on axioms: [propext, Quot.sound]
'Wave9Crown.product_weight_variance_amplification' depends on axioms: [propext, Quot.sound]
'Wave9Crown.ag_n_3_cap_witnesses_1_to_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.ag_1_3_cap_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.t74_v88_and_triple_crown_dec26_exact' does not depend on any axioms
'Wave9Crown.P05Paley.exact_sarkozy_733' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.P05Paley.exact_sarkozy_757' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.P05Paley.exact_sarkozy_761' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.P05Paley.exact_sarkozy_769' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.P05Paley.exact_sarkozy_773' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.P05Paley.exact_sarkozy_797' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.P05Paley.exact_sarkozy_809' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.P05Paley.exact_sarkozy_821' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.P05Paley.exact_sarkozy_829' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.P05Paley.exact_sarkozy_853' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.P05Paley.exact_sarkozy_857' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.P05Paley.exact_sarkozy_877' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.P05Paley.exact_sarkozy_881' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.crt_sqDiffFree_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.erdos160_sharper_prefix_chi3_le_h' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.erdos160_same_scale_chi3_le_2h' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.chromatic_all_k_pigeonhole_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.chromatic_all_k_greedy_cyclic_translate_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.rainbow4ap_iff_no_mono3_and_no_two_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.chi3_strict_separation_at_4_and_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.control_p1_dflow_periodic_nonvac' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.control_p1_alteration_regime_necessary' does not depend on any axioms
'Wave9Crown.control_p2_bernstein_and_trapezoid_nonvac' depends on axioms: [propext, Quot.sound]
'Wave9Crown.control_p2_c07_six_premises_nonvac' does not depend on any axioms
'Wave9Crown.control_p2_c07_premise_necessity_core' does not depend on any axioms
'Wave9Crown.control_p2_c07_slack_necessity' does not depend on any axioms
'Wave9Crown.control_p2_c07m_fourth_quadrant_negative' does not depend on any axioms
'Wave9Crown.control_p3_rankin_amgm_equality_and_sub2_boundary' does not depend on any axioms
'Wave9Crown.control_p3_half_rank_concrete_r2' does not depend on any axioms
'Wave9Crown.control_p4_const_weight_and_noncap_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.control_p5_paley_nonfree_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.control_p5d_crt_product_mod65_nonvac' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.control_p6_rainbow4ap_n4_nonvac' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Crown.control_p6_aabb_refutes_rainbow' does not depend on any axioms
```
<!-- VERIFY_AXIOMS_END -->
