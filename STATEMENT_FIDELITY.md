# Statement Fidelity & Anti-Vacuity Audit (`STATEMENT_FIDELITY.md`)

**Repository:** `0thernes/erdos-142-dflow-c07-bernstein-triple-crown-paley-and-160-inverse`
**Toolchain:** `leanprover/lean4:v4.36.0` · **Zero Mathlib** · `autoImplicit = false` · `warningAsError = true`

## 1. Anti-Loophole & Definition Hygiene Checks

1. **Zero `QRat` division-by-zero junk:** `QRat` carries an explicit structural proof `den_pos : 0 < den`, preventing zero-denominator degenerate rationals everywhere.
2. **Explicit regime boundary on All-`k` Alteration:** `all_k_alteration_closed_form_bound` explicitly states `hRegime : M ≤ k * T` (the regime where the continuous optimum $p^* = (M/(kT))^{1/(k-1)} \in (0, 1]$), while `all_k_hypergraph_alteration_dichotomy` separately handles the saturated regime `k * T ≤ M → M - T ≤ |I|`, and `control_p1_alteration_regime_necessary` proves the unbounded formula is false at `(k=3, M=100, T=1, rMax=99)`.
3. **Pure-kernel bitmask soundness (zero `native_decide`):**
   - `AG(1..6, 3)` cap verifier `checkAGn3Cap` is backed by complete soundness theorems (`nodup_of_strictSorted`, `mask_bit_of_mem`, `checkPairsNoThird_sound`, `isAGn3Cap_of_check`) discharging the literal semantic definition `IsAGn3Cap n A` (`A.Nodup`, all elements `< 3^n`, and `∀ a b ∈ A, a ≠ b → f3Third n a b ∉ A`).
   - Paley–Sárközy verifier `checkSym` is backed by complete soundness (`exact_sarkozy_of_sym`) discharging the literal two-sided theorem `(IsSqDiffFree p W ∧ W.length = m) ∧ (∀ A, IsSqDiffFree p A → A.length ≤ m)` purely in the Lean kernel (`decide +kernel`, choice-free `[propext, Quot.sound]`).
4. **Explicit `REDUCTION_ONLY` boundary & premise necessity for `C07`:** `c07_six_premise_composition_reduction` is explicitly tagged `REDUCTION_ONLY`, verified non-vacuous (`control_p2_c07_six_premises_nonvac`), and stress-tested by dropping individual premises (`control_p2_c07_premise_necessity_core`, `control_p2_c07_slack_necessity`, `control_p2_c07m_fourth_quadrant_negative`).
5. **14 Pure-Kernel Controls (`Wave9Crown/NonVacuityAndControls.lean`):** Every pillar has explicit non-vacuity and/or negative control witnesses audited alongside all 12 Palomar crowns in `VerifyAxioms.lean`.

## 2. Line-by-Line Statement Fidelity Mapping

| Crown | Challenge Declaration | Literal Mathematical Statement | Scope / Caveat |
|---|---|---|---|
| `C1` | `C1_AllK_DFlow_Sandwich_And_Dyadic_Reciprocal` | All-`k` periodic `D`-flow lower/upper sandwiches + exact `QRat` dyadic harmonic envelope | Exact cleared-integer / `QRat` form; no `Real` limits |
| `C2` | `C2_AllK_Orbit_Gate_And_Sharp_Alteration` | Abstract bijection orbit gate + two-regime all-`k` hypergraph alteration dichotomy | `M ≤ k T` vs `k T ≤ M` explicitly separated |
| `C3` | `C3_Bernstein_AllDegree_Engine` | All-degree `QRat` Bernstein partition of unity, `[0,1]` envelope, monomial conversion, de Casteljau lift | Exact over `QRat` (zero float) |
| `C4` | `C4_C07_Chord_Memory_And_Reduction` | Exact all-`n` chord trapezoid `c w^3 (n^2 - 1)/(6 n^2)`, defect `c w^3/(6 n^2)`, pointwise/midpoint bound, 6-premise reduction | 6-premise composition is `REDUCTION_ONLY` |
| `C5` | `C5_TubeVolume_And_AllK_Rankin_AMGM` | Sub-2 tube threshold & `10^12` `4c` gap + pure-`Nat` weighted AM-GM & Rankin level sum | Cleared-integer form |
| `C6` | `C6_HalfRank_Wall_And_Carry_Separation` | Balanced `𝔽_2^{2r} → 𝔽_2^r` single-fiber capacity wall + base-`B ≥ 3` carry contamination vs sparse `{0,1}` survival | Half-rank wall explicitly scoped to single-fiber lifts |
| `C7` | `C7_WeightVariance_Amplification` | Strict Lagrange variance gap `(∑ w)^2 < m ∑ w^2` and product-dimension lift `d ≥ 1` | Unconditional for any non-constant weights |
| `C8` | `C8_AGn3_WorldRecord_Caps_And_TripleCrown` | Pure-kernel `AG(1..6,3)` caps (`2,4,9,20,45,112`), `c(1) ≤ 2`, `3^8 = 6561 = 2187 + 4374` | Upper bounds for `n = 2..6` not re-proved |
| `C9` | `C9_Paley_Sarkozy_733_to_773` | Exact two-sided `α(P_p) = ω(P_p) = 11` for `p ∈ {733, 757, 761, 769, 773}` | Pure kernel, zero `native_decide` |
| `C10` | `C10_Paley_Sarkozy_797_to_881_And_CRT` | Exact two-sided `α(P_p) = ω(P_p)` for `p ∈ {797, 809, 821, 829, 853, 857, 877, 881}` + coprime CRT product | Pure kernel, zero `native_decide` |
| `C11` | `C11_Erdos160_Prefix_And_SameScale_Bridges` | `χ_3(⌊(2N+1)/3⌋) ≤ h(N)` and `χ_3(N) ≤ 2 h(N)` for all `N, c` | Unconditional for all `N` |
| `C12` | `C12_AllK_Greedy_CyclicTranslate_And_TwoPair` | `N ≤ c r_k(N)`, all-`k` greedy cyclic-translate coloring `χ_k(N) ≤ t`, `AABB/ABAB/ABBA` equivalence, `N=4,13` separations | Unconditional; asymptotic `h(N)` open |
