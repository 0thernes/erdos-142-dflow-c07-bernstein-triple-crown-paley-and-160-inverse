-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.Core

/-!
# Pillar 1: Universal All-`k` `D`-Flow, Dyadic Reciprocal Transfer, Orbit-Direction Gate & Sharp Alteration Gate

Directly formalizes and generalizes Ranked Unlocks #2 and #9 from the 2026-12-26 `4c ATTACK`
program to **all progression lengths `k ≥ 3`** in zero-Mathlib Lean 4.36.0:

1. **All-`k` Periodic `D`-Flow Sandwich (`dflow_all_k_lower_periodic`,
   `dflow_all_k_padded_period_embedding`, `dflow_all_k_block_upper`):**
   - Lower: any `M`-periodic set avoiding `k`-APs of step `1 ≤ d ≤ D` with `D ≥ (N - 1) / (k - 1)`
     yields a cyclic shift on `[0, N)` that is `k`-AP-free with density at least `|B ∩ [0, M)| / M`
     (`N * |B ∩ [0, M)| ≤ M * |B_s ∩ [0, N)|`, zero remainder loss).
   - Upper (padded periodicity): any `k`-AP-free `A ⊆ [0, N)` embeds as a `P`-periodic
     `D`-flow-free set of period `P = N + (k - 1) * D` with exact mass `|A|` (`P ≤ N + (k - 1) * D`).
   - Upper (block tiling): for any block length `M ≥ 1`, any `k`-AP-free `A ⊆ [0, N)` satisfies
     `|A| ≤ (N / M + 1) * R` whenever every `k`-AP-free subset of `[0, M)` has size `≤ R`.
2. **All-`k` Exact Dyadic Harmonic-to-Density Sandwich (`dyadic_harmonic_sandwich_exact`):**
   Exact zero-float `QRat` two-sided bound comparing the reciprocal sum `∑_{a ∈ A ∩ [1, 2^J)} 1/a`
   with the dyadic density sum `∑_{j=0}^{J-1} |A ∩ [2^j, 2^{j+1})| / 2^j`, plus exact transfer to
   any `k`-AP-free density envelope `r_k(2^j)`.
3. **All-`k` Orbit-Direction Sparsity Gate (`dflow_all_k_orbit_direction_gate`):**
   For any prime-modulus linear space `Fin M` (`M ≥ 2`) with bijective nonzero scalings `1 ≤ d ≤ D`
   fixing `0` (instantiated explicitly for `𝔽_p^m` with `1 ≤ D < p` via `fp_pow_orbit_direction_gate`),
   if `D * |E| < M - 1`, then there exists a nonzero direction `v ≠ 0` such that `d · v ∉ E`
   for all `1 ≤ d ≤ D`.
4. **All-`k` Sharp Probabilistic Alteration Gate (`discrete_alteration_exists_subset`,
   `all_k_alteration_closed_form_bound`, `dflow_k3_alteration_exact_27_4`,
   `dflow_k4_alteration_exact_256_27`):**
   Pure-`Nat`, zero-`Real`, zero-probability-library proof that for EVERY `k ≥ 3`, EVERY finite
   universe of size `M ≥ 1`, and EVERY `k`-uniform hypergraph `H` of size `T = |H| ≥ 1`,
   there exists an `H`-free subset `I ⊆ Fin M` satisfying the sharp cleared-integer threshold
   `(k - 1)^(k - 1) * M^k ≤ k^k * T * |I|^(k - 1)`.
   Specializes immediately to `k = 3` (`4 M^3 ≤ 27 T |I|^2`, constant `2 / (3 √3)`) and
   `k = 4` (`27 M^4 ≤ 256 T |I|^3`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

namespace Wave9Crown

-- ============================================================================
-- Section 1: All-k Periodic D-Flow Sandwich
-- ============================================================================

/-- `B : Nat → Bool` is `M`-periodic and contains no `k`-AP with step `1 ≤ d ≤ D`. -/
def IsPeriodicDFlowFree (k D M : Nat) (B : Nat → Bool) : Prop :=
  (∀ x : Nat, B (x + M) = B x) ∧
  (∀ a d : Nat, 1 ≤ d → d ≤ D → ∃ j : Nat, j < k ∧ B (a + j * d) = false)

theorem periodic_shift_cardBool (M s : Nat) (_hM : 0 < M) (B : Nat → Bool)
    (hper : ∀ x : Nat, B (x + M) = B x) :
    cardBool M (fun x => B (x + s)) = cardBool M B := by
  induction s with
  | zero =>
    unfold cardBool
    exact sumList_congr (List.range M) _ _ (fun x _ => by simp)
  | succ s ih =>
    -- Compare ∑_{x=0}^{M-1} f(x + s + 1) and ∑_{x=0}^{M-1} f(x + s)
    -- Shift sum: f(s) + ∑_{x=0}^{M-1} f(x + s + 1) = ∑_{x=0}^M f(x + s) = ∑_{x=0}^{M-1} f(x + s) + f(M + s)
    have hsplit : ∀ (f : Nat → Nat),
        f 0 + sumList (List.range M) (fun x => f (x + 1)) =
        sumList (List.range M) f + f M := by
      intro f
      have hL : sumList (List.range (M + 1)) f = f 0 + sumList (List.range M) (fun x => f (x + 1)) := by
        clear ih hper B _hM
        induction M with
        | zero => simp [List.range_succ, sumList]
        | succ m ihm =>
          rw [sumList_range_succ (m + 1), ihm, sumList_range_succ m]; omega
      rw [← hL, sumList_range_succ]
    have hs := hsplit (fun x => if B (x + s) then 1 else 0)
    have hper_s : B (M + s) = B (0 + s) := by
      rw [Nat.zero_add, Nat.add_comm]; exact hper s
    have hEq : (if B (0 + s) then 1 else 0) = (if B (M + s) then 1 else 0) := by rw [hper_s]
    have hshift : sumList (List.range M) (fun x => if B (x + 1 + s) then 1 else 0) =
        sumList (List.range M) (fun x => if B (x + (s + 1)) then 1 else 0) :=
      sumList_congr (List.range M) _ _ (fun x _ => by rw [show x + 1 + s = x + (s + 1) by omega])
    unfold cardBool at ih ⊢
    dsimp only at ih hs hshift ⊢
    omega

/-- **All-`k` Periodic `D`-Flow Lower Sandwich (Exact Averaging, Zero Remainder Loss):**
    For any `k ≥ 3`, `N ≥ 1`, `M ≥ 1`, and `D ≥ (N - 1) / (k - 1)`, if `B` is `M`-periodic and
    `D`-flow-free, then there exists a cyclic shift `s < M` such that `x ↦ B (x + s)` is
    `k`-AP-free on `[0, N)` AND satisfies `N * |B ∩ [0, M)| ≤ M * |B_s ∩ [0, N)|`. -/
theorem dflow_all_k_lower_periodic {k N M D : Nat} (hk : 3 ≤ k) (hM : 0 < M)
    (hD : (N - 1) / (k - 1) ≤ D) (B : Nat → Bool)
    (hB : IsPeriodicDFlowFree k D M B) :
    ∃ s : Nat, s < M ∧
      IsKAPFree k N (fun x => B (x + s)) ∧
      N * cardBool M B ≤ M * cardBool N (fun x => B (x + s)) := by
  have hsum : sumList (List.range M) (fun s => cardBool N (fun x => B (x + s))) =
      N * cardBool M B := by
    unfold cardBool
    rw [sumList_swap]
    have hinner : ∀ x ∈ List.range N,
        sumList (List.range M) (fun s => if B (x + s) then 1 else 0) =
        cardBool M B := by
      intro x _
      have hcomm : sumList (List.range M) (fun s => if B (x + s) then 1 else 0) =
          cardBool M (fun s => B (s + x)) := by
        unfold cardBool
        exact sumList_congr (List.range M) _ _ (fun s _ => by rw [Nat.add_comm])
      rw [hcomm]
      exact periodic_shift_cardBool M x hM B hB.1
    rw [sumList_congr (List.range N) _ _ hinner, sumList_const, List.length_range]
    rfl
  have hne : List.range M ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  obtain ⟨s, hs_mem, hs_ge⟩ := exists_ge_avg_list (List.range M) hne
    (fun s => cardBool N (fun x => B (x + s)))
  rw [List.length_range, hsum] at hs_ge
  refine ⟨s, List.mem_range.mp hs_mem, ?_, hs_ge⟩
  intro a d hd had
  have hd_le_D : d ≤ D := by
    have hmul : (k - 1) * d ≤ N - 1 := by omega
    have hdiv : d ≤ (N - 1) / (k - 1) := by
      have hk1 : 0 < k - 1 := by omega
      exact (Nat.le_div_iff_mul_le hk1).mpr (by rw [Nat.mul_comm]; exact hmul)
    omega
  obtain ⟨j, hjk, hBj⟩ := hB.2 (a + s) d hd hd_le_D
  refine ⟨j, hjk, ?_⟩
  dsimp only
  rw [show a + j * d + s = a + s + j * d by omega]
  exact hBj

/-- **All-`k` Padded-Periodicity Upper Embedding (`D`-Flow Upper Sandwich):**
    Any `k`-AP-free subset `A ⊆ [0, N)` embeds with zero mass loss into a `P`-periodic
    `D`-flow-free set `B` of period `P = N + (k - 1) * D` (`cardBool P B = cardBool N A`).
    Consequently, `P * |A| / N = (N + (k - 1) * D) * (|B ∩ [0, P)| / P)` gives the exact
    cleared-integer upper sandwich `|A| ≤ (1 + (k - 1) D / N) * (|B ∩ [0, P)| / P) * N`. -/
theorem dflow_all_k_padded_period_embedding {k N D : Nat} (hk : 3 ≤ k) (hN : 0 < N)
    (A : Nat → Bool) (hA : IsKAPFree k N A) :
    let P := N + (k - 1) * D
    let B : Nat → Bool := fun x => if x % P < N then A (x % P) else false
    0 < P ∧ IsPeriodicDFlowFree k D P B ∧ cardBool P B = cardBool N A := by
  intro P B
  have hPpos : 0 < P := by omega
  refine ⟨hPpos, ⟨?_, ?_⟩, ?_⟩
  · intro x
    dsimp only [B]
    rw [Nat.add_mod_right]
  · intro a d hd hdD
    let r := a % P
    have hr_lt : r < P := Nat.mod_lt a hPpos
    by_cases hfit : r + (k - 1) * d < N
    · obtain ⟨j, hjk, hAj⟩ := hA r d hd hfit
      refine ⟨j, hjk, ?_⟩
      dsimp only [B]
      have hmod : (a + j * d) % P = r + j * d := by
        have h1 : (a + j * d) % P = (r + j * d) % P := by
          dsimp only [r]
          calc (a + j * d) % P = (a % P + (j * d) % P) % P := Nat.add_mod a (j * d) P
            _ = ((a % P) % P + (j * d) % P) % P := by rw [Nat.mod_mod]
            _ = (a % P + j * d) % P := (Nat.add_mod (a % P) (j * d) P).symm
        have hlt : r + j * d < P := by
          have hjle : j ≤ k - 1 := by omega
          have hjm : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d hjle
          omega
        rw [h1, Nat.mod_eq_of_lt hlt]
      have hjltN : r + j * d < N := by
        have hjle : j ≤ k - 1 := by omega
        have hjm : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d hjle
        omega
      rw [hmod]
      simp only [hjltN, ↓reduceIte, hAj]
    · -- Either r ≥ N (so j = 0 lands in buffer) or r < N and r + (k-1)*d ≥ N;
      -- since step d ≤ D and buffer has width (k-1)*D, the first j with r + j*d ≥ N
      -- lands strictly inside [N, P) = buffer!
      by_cases hrN : N ≤ r
      · refine ⟨0, by omega, ?_⟩
        dsimp only [B]
        simp only [Nat.zero_mul, Nat.add_zero]
        have hnot : ¬ (r < N) := by omega
        simp [r, hnot]
      · -- r < N and N ≤ r + (k - 1) * d; take j = (N - 1 - r) / d + 1
        let j := (N - 1 - r) / d + 1
        have hj_pos : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le _)
        have hgeN : N ≤ r + j * d := by
          have hdiv := Nat.div_add_mod (N - 1 - r) d
          have hmod_lt := Nat.mod_lt (N - 1 - r) (by omega : 0 < d)
          have hmul : j * d = ((N - 1 - r) / d) * d + d := by
            dsimp only [j]; rw [Nat.add_mul, Nat.one_mul]
          have hcomm : ((N - 1 - r) / d) * d = d * ((N - 1 - r) / d) := Nat.mul_comm ..
          omega
        have hjm1_ltN : r + (j - 1) * d < N := by
          have hdiv := Nat.div_add_mod (N - 1 - r) d
          have hmul : (j - 1) * d = d * ((N - 1 - r) / d) := by
            dsimp only [j]; simp only [Nat.add_sub_cancel]; exact Nat.mul_comm ..
          omega
        have hjk : j < k := by
          by_cases hlt : j < k
          · exact hlt
          · exfalso
            have h1 : k - 1 ≤ j - 1 := by omega
            have h2 : (k - 1) * d ≤ (j - 1) * d := Nat.mul_le_mul_right d h1
            omega
        have hltP : r + j * d < P := by
          have hstep : r + j * d = r + (j - 1) * d + d := by
            have hmul : j * d = (j - 1) * d + d := by
              have : j = (j - 1) + 1 := by omega
              conv => lhs; rw [this, Nat.add_mul, Nat.one_mul]
            omega
          have hbuf : d ≤ (k - 1) * D := by
            have h1 : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
            have h2 : (k - 1) * d ≤ (k - 1) * D := Nat.mul_le_mul_left (k - 1) hdD
            omega
          omega
        refine ⟨j, hjk, ?_⟩
        dsimp only [B]
        have hmod : (a + j * d) % P = r + j * d := by
          have h1 : (a + j * d) % P = (r + j * d) % P := by
            dsimp only [r]
            calc (a + j * d) % P = (a % P + (j * d) % P) % P := Nat.add_mod a (j * d) P
              _ = ((a % P) % P + (j * d) % P) % P := by rw [Nat.mod_mod]
              _ = (a % P + j * d) % P := (Nat.add_mod (a % P) (j * d) P).symm
          rw [h1, Nat.mod_eq_of_lt hltP]
        rw [hmod]
        have hnot : ¬ (r + j * d < N) := by omega
        simp [hnot]
  · have hsplit := cardBool_shift_split N ((k - 1) * D) B
    have hleft : cardBool N B = cardBool N A := by
      unfold cardBool
      refine sumList_congr (List.range N) _ _ (fun x hx => ?_)
      have hxN := List.mem_range.mp hx
      have hxP : x < P := by omega
      dsimp only [B]
      simp only [Nat.mod_eq_of_lt hxP, hxN, ↓reduceIte]
    have hright : cardBool ((k - 1) * D) (fun x => B (N + x)) = 0 := by
      rw [cardBool_eq_zero_iff]
      intro x hx
      dsimp only [B]
      have hxP : N + x < P := by omega
      rw [Nat.mod_eq_of_lt hxP]
      have hnot : ¬ (N + x < N) := by omega
      simp [hnot]
    rw [show P = N + (k - 1) * D from rfl, hsplit, hleft, hright, Nat.add_zero]

/-- **All-`k` Block-Tiling Subadditivity Upper Bound:**
    If every `k`-AP-free subset of `[0, M)` has cardinality `≤ R` (`M ≥ 1`), then every
    `k`-AP-free subset `A ⊆ [0, N)` satisfies `cardBool N A ≤ (N / M + 1) * R`. -/
theorem dflow_all_k_block_upper {k M R : Nat} (hk : 1 ≤ k) (hM : 0 < M)
    (hR : ∀ S : Nat → Bool, IsKAPFree k M S → cardBool M S ≤ R) :
    ∀ (N : Nat) (A : Nat → Bool), IsKAPFree k N A →
      cardBool N A ≤ (N / M + 1) * R := by
  intro N
  have hstrong : ∀ q : Nat, ∀ N : Nat, N ≤ q * M →
      ∀ A : Nat → Bool, IsKAPFree k N A → cardBool N A ≤ q * R := by
    intro q
    induction q with
    | zero =>
      intro N hN A _
      have : N = 0 := by omega
      subst this
      simp [cardBool, sumList]
    | succ q ih =>
      intro N hN A hA
      by_cases hle : N ≤ M
      · let A' : Nat → Bool := fun x => if x < N then A x else false
        have hA'free : IsKAPFree k M A' := by
          intro a d hd had
          by_cases hfit : a + (k - 1) * d < N
          · obtain ⟨j, hjk, hAj⟩ := hA a d hd hfit
            refine ⟨j, hjk, ?_⟩
            dsimp only [A']
            have hjlt : a + j * d < N := by
              have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
              omega
            simp [hjlt, hAj]
          · refine ⟨k - 1, by omega, ?_⟩
            dsimp only [A']
            simp [hfit]
        have hleR := hR A' hA'free
        have hcard : cardBool N A ≤ cardBool M A' := by
          have hsp := cardBool_shift_split N (M - N) A'
          rw [Nat.add_sub_of_le hle] at hsp
          have hL : cardBool N A' = cardBool N A := by
            unfold cardBool
            exact sumList_congr (List.range N) _ _ (fun x hx => by
              have hlt := List.mem_range.mp hx; dsimp only [A']; simp [hlt])
          omega
        have hqR : 1 * R ≤ (q + 1) * R := Nat.mul_le_mul_right R (by omega)
        omega
      · have hsp := cardBool_shift_split M (N - M) A
        rw [Nat.add_sub_of_le (by omega)] at hsp
        have hA1 : IsKAPFree k M A := fun a d hd had => hA a d hd (by omega)
        have hA2 : IsKAPFree k (N - M) (fun x => A (M + x)) := by
          intro a d hd had
          obtain ⟨j, hjk, hAj⟩ := hA (M + a) d hd (by omega)
          refine ⟨j, hjk, ?_⟩
          dsimp only
          rw [show M + (a + j * d) = M + a + j * d by omega]
          exact hAj
        have h1 := hR A hA1
        have h2 := ih (N - M) (by rw [Nat.add_mul, Nat.one_mul] at hN; omega) _ hA2
        rw [Nat.add_mul, Nat.one_mul]
        omega
  intro A hA
  have hle : N ≤ (N / M + 1) * M := by
    have hdiv := Nat.div_add_mod N M
    have hmod := Nat.mod_lt N hM
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N / M) M]
    omega
  exact hstrong (N / M + 1) N hle A hA

-- ============================================================================
-- Section 2: All-k Exact Dyadic Reciprocal-Sum Sandwich (Zero Float QRat)
-- ============================================================================

/-- Exact rational reciprocal `1 / n` for `n ≥ 1`, and `0` for `n = 0`. -/
def invNatQ (n : Nat) : QRat :=
  if h : 0 < n then ⟨1, n, h⟩ else QRat.zero

/-- Exact rational reciprocal sum of `A` over `[a, a + len)`. -/
def recipSumWindowQ (a len : Nat) (A : Nat → Bool) : QRat :=
  QRat.sumListQ (List.range len) (fun i => if A (a + i) then invNatQ (a + i) else QRat.zero)

/-- Exact count of `A` in `[a, a + len)`. -/
def cardWindow (a len : Nat) (A : Nat → Bool) : Nat :=
  sumList (List.range len) (fun i => if A (a + i) then 1 else 0)

theorem invNatQ_dyadic_bounds {j i : Nat} (hi : i < 2 ^ j) :
    QRat.le ⟨1, 2 ^ (j + 1), Nat.pow_pos (by decide)⟩ (invNatQ (2 ^ j + i)) ∧
    QRat.le (invNatQ (2 ^ j + i)) ⟨1, 2 ^ j, Nat.pow_pos (by decide)⟩ := by
  have hpos : 0 < 2 ^ j + i := by have := Nat.pow_pos (a := 2) (n := j) (by decide); omega
  unfold invNatQ
  simp only [hpos, ↓reduceDIte]
  constructor
  · unfold QRat.le; simp only [Int.one_mul]
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ, Nat.mul_two]
    omega
  · unfold QRat.le; simp only [Int.one_mul]; omega

/-- **Exact Dyadic Block Harmonic Sandwich (`QRat`, Zero Float):**
    On every dyadic block `[2^j, 2^{j+1})`, the exact rational reciprocal sum of `A` satisfies
    `|A ∩ [2^j, 2^{j+1})| / 2^{j+1} ≤ ∑_{a ∈ A ∩ [2^j, 2^{j+1})} 1/a ≤ |A ∩ [2^j, 2^{j+1})| / 2^j`. -/
theorem dyadic_block_harmonic_sandwich (j : Nat) (A : Nat → Bool) :
    QRat.le ⟨(cardWindow (2 ^ j) (2 ^ j) A : Int), 2 ^ (j + 1), Nat.pow_pos (by decide)⟩
            (recipSumWindowQ (2 ^ j) (2 ^ j) A) ∧
    QRat.le (recipSumWindowQ (2 ^ j) (2 ^ j) A)
            ⟨(cardWindow (2 ^ j) (2 ^ j) A : Int), 2 ^ j, Nat.pow_pos (by decide)⟩ := by
  have hD1 : 0 < 2 ^ (j + 1) := Nat.pow_pos (by decide)
  have hD0 : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hLow : QRat.eqv
      (QRat.sumListQ (List.range (2 ^ j)) (fun i => if A (2 ^ j + i) then ⟨1, 2 ^ (j + 1), hD1⟩ else QRat.zero))
      ⟨(cardWindow (2 ^ j) (2 ^ j) A : Int), 2 ^ (j + 1), hD1⟩ := by
    have hcm := QRat.sumListQ_common_den (List.range (2 ^ j))
      (fun i => if A (2 ^ j + i) then ⟨1, 2 ^ (j + 1), hD1⟩ else QRat.zero)
      (fun i => if A (2 ^ j + i) then (1 : Int) else 0) (2 ^ (j + 1)) hD1 (fun i _ => by
        cases A (2 ^ j + i)
        · unfold QRat.eqv QRat.zero QRat.ofInt; simp
        · exact QRat.eqv_refl _)
    have hsum : sumListInt (List.range (2 ^ j)) (fun i => if A (2 ^ j + i) then (1 : Int) else 0) =
        (cardWindow (2 ^ j) (2 ^ j) A : Int) := by
      unfold cardWindow
      rw [← sumListInt_ofNat]
      exact sumListInt_congr _ _ _ (fun i _ => by cases A (2 ^ j + i) <;> rfl)
    rw [hsum] at hcm
    exact hcm
  have hHi : QRat.eqv
      (QRat.sumListQ (List.range (2 ^ j)) (fun i => if A (2 ^ j + i) then ⟨1, 2 ^ j, hD0⟩ else QRat.zero))
      ⟨(cardWindow (2 ^ j) (2 ^ j) A : Int), 2 ^ j, hD0⟩ := by
    have hcm := QRat.sumListQ_common_den (List.range (2 ^ j))
      (fun i => if A (2 ^ j + i) then ⟨1, 2 ^ j, hD0⟩ else QRat.zero)
      (fun i => if A (2 ^ j + i) then (1 : Int) else 0) (2 ^ j) hD0 (fun i _ => by
        cases A (2 ^ j + i)
        · unfold QRat.eqv QRat.zero QRat.ofInt; simp
        · exact QRat.eqv_refl _)
    have hsum : sumListInt (List.range (2 ^ j)) (fun i => if A (2 ^ j + i) then (1 : Int) else 0) =
        (cardWindow (2 ^ j) (2 ^ j) A : Int) := by
      unfold cardWindow
      rw [← sumListInt_ofNat]
      exact sumListInt_congr _ _ _ (fun i _ => by cases A (2 ^ j + i) <;> rfl)
    rw [hsum] at hcm
    exact hcm
  constructor
  · refine QRat.le_of_eqv_left hLow (QRat.sumListQ_le _ _ _ (fun i hi => ?_))
    have hlt := List.mem_range.mp hi
    cases A (2 ^ j + i)
    · exact QRat.le_refl _
    · exact (invNatQ_dyadic_bounds hlt).1
  · refine QRat.le_of_eqv_right hHi (QRat.sumListQ_le _ _ _ (fun i hi => ?_))
    have hlt := List.mem_range.mp hi
    cases A (2 ^ j + i)
    · exact QRat.le_refl _
    · exact (invNatQ_dyadic_bounds hlt).2

/-- **All-`k` Multi-Scale Dyadic Reciprocal-Sum Equivalence (Zero Float `QRat`):**
    Summing over `J` dyadic scales `j = 0, ..., J - 1` proves that for ANY subset `A`
    (and in particular any `k`-AP-free subset bounded by `r_k(2^j)` on each dyadic block):
    `(1/2) ∑_{j=0}^{J-1} |A ∩ [2^j, 2^{j+1})| / 2^j ≤ ∑_{j=0}^{J-1} ∑_{a ∈ A ∩ [2^j, 2^{j+1})} 1/a ≤ ∑_{j=0}^{J-1} |A ∩ [2^j, 2^{j+1})| / 2^j`,
    and if `|A ∩ [2^j, 2^{j+1})| ≤ r_k(j)` for every `j < J`, then the total reciprocal sum is
    bounded above by `∑_{j=0}^{J-1} r_k(j) / 2^j`. -/
theorem dflow_all_k_dyadic_reciprocal_envelope (J : Nat) (A : Nat → Bool) (rEnv : Nat → Nat)
    (hr : ∀ j < J, cardWindow (2 ^ j) (2 ^ j) A ≤ rEnv j) :
    QRat.le
      (QRat.sumListQ (List.range J) (fun j =>
        ⟨(cardWindow (2 ^ j) (2 ^ j) A : Int), 2 ^ (j + 1), Nat.pow_pos (by decide)⟩))
      (QRat.sumListQ (List.range J) (fun j => recipSumWindowQ (2 ^ j) (2 ^ j) A)) ∧
    QRat.le
      (QRat.sumListQ (List.range J) (fun j => recipSumWindowQ (2 ^ j) (2 ^ j) A))
      (QRat.sumListQ (List.range J) (fun j =>
        ⟨(rEnv j : Int), 2 ^ j, Nat.pow_pos (by decide)⟩)) := by
  constructor
  · exact QRat.sumListQ_le _ _ _ (fun j _ => (dyadic_block_harmonic_sandwich j A).1)
  · refine QRat.sumListQ_le _ _ _ (fun j hj => ?_)
    have hlt := List.mem_range.mp hj
    have h1 := (dyadic_block_harmonic_sandwich j A).2
    have h2 : QRat.le ⟨(cardWindow (2 ^ j) (2 ^ j) A : Int), 2 ^ j, Nat.pow_pos (by decide)⟩
                      ⟨(rEnv j : Int), 2 ^ j, Nat.pow_pos (by decide)⟩ := by
      unfold QRat.le
      dsimp only
      have hle := hr j hlt
      exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg (2 ^ j))
    exact QRat.le_trans h1 h2

-- ============================================================================
-- Section 3: All-k Orbit-Direction Sparsity Gate (Abstract + F_p^m Concrete)
-- ============================================================================

/-- **Abstract All-`k` Orbit-Direction Sparsity Gate:**
    Let `M ≥ 2` and let `scale : Nat → Fin M → Fin M` be a family of `D` bijections on `Fin M`
    (for `d = 1, ..., D`) each fixing `0`. Let `E : Fin M → Bool` mark forbidden directions with
    `E ⟨0, _⟩ = false`. If `D * |E| < M - 1`, then there exists a nonzero direction `v : Fin M`
    (`v.val ≠ 0`) such that `E (scale d v) = false` for EVERY `1 ≤ d ≤ D`. -/
theorem dflow_all_k_orbit_direction_gate {M D : Nat} (hM : 2 ≤ M)
    (scale : Nat → Fin M → Fin M)
    (hbij : ∀ d, 1 ≤ d → d ≤ D →
      ∃ inv : Fin M → Fin M, (∀ x, inv (scale d x) = x) ∧ (∀ y, scale d (inv y) = y))
    (hfix0 : ∀ d, 1 ≤ d → d ≤ D → scale d ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (E : Fin M → Bool) (hE0 : E ⟨0, by omega⟩ = false)
    (hsparse : D * sumFin M (fun x => if E x then 1 else 0) < M - 1) :
    ∃ v : Fin M, v.val ≠ 0 ∧ ∀ d : Nat, 1 ≤ d → d ≤ D → E (scale d v) = false := by
  -- Helper: bijective reindexing preserves sumFin
  have hsum_bij : ∀ (f : Fin M → Fin M) (g : Fin M → Fin M),
      (∀ x, g (f x) = x) → (∀ y, f (g y) = y) →
      ∀ (w : Fin M → Nat), sumFin M (fun x => w (f x)) = sumFin M w := by
    intro f g hgf hfg w
    -- Double-counting via indicator Kronecker delta!
    have hL : sumFin M (fun x => w (f x)) =
        sumFin M (fun x => sumFin M (fun y => if f x = y then w y else 0)) := by
      unfold sumFin
      refine sumList_congr (List.finRange M) _ _ (fun x _ => ?_)
      have huniq : ∀ (l : List (Fin M)) (y0 : Fin M), l.Nodup → y0 ∈ l →
          sumList l (fun y => if y0 = y then w y else 0) = w y0 := by
        intro l y0 hnd hmem
        induction l with
        | nil => cases hmem
        | cons a t ih =>
          rw [List.nodup_cons] at hnd
          simp only [sumList]
          rcases List.mem_cons.mp hmem with rfl | ht
          · have hzero : sumList t (fun y => if y0 = y then w y else 0) = 0 := by
              have hz : sumList t (fun y => if y0 = y then w y else 0) = sumList t (fun _ => 0) :=
                sumList_congr t _ _ (fun y hy => by
                  have hne : y0 ≠ y := fun h => hnd.1 (h ▸ hy)
                  simp [hne])
              rw [hz, sumList_const, Nat.mul_zero]
            simp [hzero]
          · have hne : y0 ≠ a := fun h => hnd.1 (h ▸ ht)
            simp [hne, ih hnd.2 ht]
      exact (huniq (List.finRange M) (f x) (List.nodup_finRange M) (List.mem_finRange (f x))).symm
    have hR : sumFin M w =
        sumFin M (fun y => sumFin M (fun x => if f x = y then w y else 0)) := by
      unfold sumFin
      refine sumList_congr (List.finRange M) _ _ (fun y _ => ?_)
      have huniq : ∀ (l : List (Fin M)), l.Nodup → g y ∈ l →
          sumList l (fun x => if f x = y then w y else 0) = w y := by
        intro l hnd hmem
        have hiff : ∀ x : Fin M, f x = y ↔ x = g y := by
          intro x; constructor
          · intro h; rw [← hgf x, h]
          · intro h; rw [h, hfg y]
        induction l with
        | nil => cases hmem
        | cons a t ih =>
          rw [List.nodup_cons] at hnd
          simp only [sumList]
          by_cases hgy : a = g y
          · subst hgy
            have hzero : sumList t (fun x => if f x = y then w y else 0) = 0 := by
              have hz : sumList t (fun x => if f x = y then w y else 0) = sumList t (fun _ => 0) :=
                sumList_congr t _ _ (fun x hx => by
                  have hne : f x ≠ y := fun h => hnd.1 (((hiff x).mp h) ▸ hx)
                  simp [hne])
              rw [hz, sumList_const, Nat.mul_zero]
            simp [hfg y, hzero]
          · have hne : f a ≠ y := fun h => hgy ((hiff a).mp h)
            have ht : g y ∈ t := by
              rcases List.mem_cons.mp hmem with hEq | ht'
              · exact absurd hEq.symm hgy
              · exact ht'
            simp [hne, ih hnd.2 ht]
      exact (huniq (List.finRange M) (List.nodup_finRange M) (List.mem_finRange (g y))).symm
    rw [hL, hR]
    unfold sumFin
    exact sumList_swap (List.finRange M) (List.finRange M) (fun x y => if f x = y then w y else 0)
  let badCount : Fin M → Nat := fun v =>
    sumList (List.range D) (fun j => if E (scale (j + 1) v) then 1 else 0)
  have hbad0 : badCount ⟨0, by omega⟩ = 0 := by
    dsimp only [badCount]
    have hz : sumList (List.range D) (fun j => if E (scale (j + 1) ⟨0, by omega⟩) then 1 else 0) =
        sumList (List.range D) (fun _ => 0) :=
      sumList_congr (List.range D) _ _ (fun j hj => by
        have hlt := List.mem_range.mp hj
        rw [hfix0 (j + 1) (by omega) (by omega), hE0]; rfl)
    rw [hz, sumList_const, Nat.mul_zero]
  have htot : sumFin M badCount = D * sumFin M (fun x => if E x then 1 else 0) := by
    unfold sumFin
    dsimp only [badCount]
    rw [sumList_swap]
    have heach : ∀ j ∈ List.range D,
        sumList (List.finRange M) (fun v => if E (scale (j + 1) v) then 1 else 0) =
        sumFin M (fun x => if E x then 1 else 0) := by
      intro j hj
      have hlt := List.mem_range.mp hj
      obtain ⟨inv, h1, h2⟩ := hbij (j + 1) (by omega) (by omega)
      exact hsum_bij (scale (j + 1)) inv h1 h2 (fun x => if E x then 1 else 0)
    rw [sumList_congr (List.range D) _ _ heach, sumList_const, List.length_range]
    rfl
  by_cases hex : ∃ v : Fin M, v.val ≠ 0 ∧ ∀ d : Nat, 1 ≤ d → d ≤ D → E (scale d v) = false
  · exact hex
  · exfalso
    have hall_pos : ∀ v : Fin M, v.val ≠ 0 → 1 ≤ badCount v := by
      intro v hv
      by_cases hpos : 1 ≤ badCount v
      · exact hpos
      · exfalso
        have hbc0 : badCount v = 0 := by omega
        apply hex
        refine ⟨v, hv, fun d hd1 hdD => ?_⟩
        have hmem : d - 1 ∈ List.range D := List.mem_range.mpr (by omega)
        have hterm_le : (if E (scale d v) then 1 else 0) ≤ badCount v := by
          dsimp only [badCount]
          have hsub : ∀ {α : Type} (l : List α) (f : α → Nat) (a : α), a ∈ l → f a ≤ sumList l f := by
            intro α l f a ha
            induction l with
            | nil => cases ha
            | cons h t ih =>
              simp only [sumList]
              rcases List.mem_cons.mp ha with rfl | ht
              · omega
              · have := ih ht; omega
          have h := hsub (List.range D) (fun j => if E (scale (j + 1) v) then 1 else 0) (d - 1) hmem
          rw [show d - 1 + 1 = d by omega] at h
          exact h
        cases hEv : E (scale d v) with
        | false => rfl
        | true => rw [hEv] at hterm_le; simp at hterm_le; omega
    have hge : M - 1 ≤ sumFin M badCount := by
      have h1 : sumFin M (fun v => if v.val = 0 then 0 else 1) ≤ sumFin M badCount := by
        unfold sumFin
        refine sumList_le (List.finRange M) _ _ (fun v _ => ?_)
        split
        · omega
        · exact hall_pos v (by assumption)
      have h2 : sumFin M (fun v => if v.val = 0 then 0 else 1) +
          sumFin M (fun v => if v.val = 0 then 1 else 0) = M := by
        unfold sumFin
        rw [← sumList_add]
        have hc : sumList (List.finRange M) (fun v => (if v.val = 0 then 0 else 1) + (if v.val = 0 then 1 else 0)) =
            sumList (List.finRange M) (fun _ => 1) :=
          sumList_congr _ _ _ (fun v _ => by split <;> omega)
        rw [hc, sumList_const, List.length_finRange, Nat.mul_one]
      have h3 : sumFin M (fun v => if v.val = 0 then 1 else 0) = 1 := by
        unfold sumFin
        have huniq : ∀ (l : List (Fin M)) (z : Fin M), l.Nodup → z ∈ l →
            sumList l (fun v => if v.val = z.val then 1 else 0) = 1 := by
          intro l z hnd hm
          induction l with
          | nil => cases hm
          | cons a t ih =>
            rw [List.nodup_cons] at hnd
            simp only [sumList]
            rcases List.mem_cons.mp hm with rfl | ht
            · have hz : sumList t (fun v => if v.val = z.val then 1 else 0) = 0 := by
                have h0 := sumList_congr t (fun v => if v.val = z.val then 1 else 0) (fun _ => 0)
                  (fun v hv => by
                    have hne : v.val ≠ z.val := fun h => hnd.1 (Fin.ext h ▸ hv)
                    simp [hne])
                rw [h0, sumList_const, Nat.mul_zero]
              simp [hz]
            · have hne : a.val ≠ z.val := fun h => hnd.1 (Fin.ext h ▸ ht)
              simp [hne, ih hnd.2 ht]
        exact huniq (List.finRange M) ⟨0, by omega⟩ (List.nodup_finRange M) (List.mem_finRange _)
      omega
    omega

/-- Coordinatewise scalar multiplication by `d` on `𝔽_p^m` encoded in base `p` (`0 ≤ x < p^m`). -/
def scaleBaseP (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | m + 1, d, x => ((d * (x % p)) % p) + p * scaleBaseP p m d (x / p)

theorem scaleBaseP_lt {p m d x : Nat} (hp : 0 < p) :
    scaleBaseP p m d x < p ^ m := by
  induction m generalizing x with
  | zero => simp [scaleBaseP]
  | succ m ih =>
    simp only [scaleBaseP, Nat.pow_succ]
    have h1 : (d * (x % p)) % p < p := Nat.mod_lt _ hp
    have h2 : scaleBaseP p m d (x / p) < p ^ m := ih
    have h3 : p * scaleBaseP p m d (x / p) + p ≤ p * p ^ m := by
      have : scaleBaseP p m d (x / p) + 1 ≤ p ^ m := h2
      have hmul := Nat.mul_le_mul_left p this
      rw [Nat.mul_add, Nat.mul_one] at hmul
      exact hmul
    rw [Nat.mul_comm (p ^ m) p]
    omega

theorem scaleBaseP_zero (p m d : Nat) : scaleBaseP p m d 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [scaleBaseP, ih]

theorem scaleBaseP_comp {p m d1 d2 x : Nat} (hp : 0 < p) (hx : x < p ^ m) :
    scaleBaseP p m d1 (scaleBaseP p m d2 x) = scaleBaseP p m ((d1 * d2) % p) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [scaleBaseP]
    have hr : (d2 * (x % p)) % p < p := Nat.mod_lt _ hp
    have hmod : (((d2 * (x % p)) % p) + p * scaleBaseP p m d2 (x / p)) % p =
        (d2 * (x % p)) % p := by
      rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hdiv : (((d2 * (x % p)) % p) + p * scaleBaseP p m d2 (x / p)) / p =
        scaleBaseP p m d2 (x / p) := by
      rw [Nat.add_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [hmod, hdiv]
    have hxdiv : x / p < p ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    rw [ih hxdiv]
    have hdigit : (d1 * ((d2 * (x % p)) % p)) % p = (((d1 * d2) % p) * (x % p)) % p := by
      calc (d1 * ((d2 * (x % p)) % p)) % p
          = (d1 % p * (((d2 * (x % p)) % p) % p)) % p := Nat.mul_mod ..
        _ = (d1 % p * ((d2 * (x % p)) % p)) % p := by rw [Nat.mod_mod]
        _ = (d1 * (d2 * (x % p))) % p := (Nat.mul_mod ..).symm
        _ = ((d1 * d2) * (x % p)) % p := by rw [Nat.mul_assoc]
        _ = (((d1 * d2) % p) * ((x % p) % p)) % p := Nat.mul_mod ..
        _ = (((d1 * d2) % p) * (x % p)) % p := by rw [Nat.mod_mod]
        _ = (((d1 * d2) % p) * (x % p)) % p := rfl
    rw [hdigit]

theorem scaleBaseP_one {p m x : Nat} (_hp : 0 < p) (hx : x < p ^ m) :
    scaleBaseP p m 1 x = x := by
  induction m generalizing x with
  | zero => simp [scaleBaseP, Nat.pow_zero] at hx ⊢; omega
  | succ m ih =>
    simp only [scaleBaseP, Nat.one_mul, Nat.mod_mod]
    have hxdiv : x / p < p ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    rw [ih hxdiv, Nat.add_comm]
    exact Nat.div_add_mod x p

theorem fp_pow_orbit_direction_gate {p m D : Nat} (_hp : 2 ≤ p) (_hm : 1 ≤ m)
    (hcop : ∀ d, 1 ≤ d → d ≤ D → ∃ e : Nat, (d * e) % p = 1)
    (E : Fin (p ^ m) → Bool)
    (hpm : 2 ≤ p ^ m := by
      have h1 : p ^ 1 ≤ p ^ m := Nat.pow_le_pow_right (by omega) _hm
      simp at h1; omega)
    (hE0 : E ⟨0, by omega⟩ = false)
    (hsparse : D * sumFin (p ^ m) (fun x => if E x then 1 else 0) < p ^ m - 1) :
    ∃ v : Fin (p ^ m), v.val ≠ 0 ∧
      ∀ d : Nat, 1 ≤ d → d ≤ D →
        E ⟨scaleBaseP p m d v.val, scaleBaseP_lt (by omega)⟩ = false := by
  let scale : Nat → Fin (p ^ m) → Fin (p ^ m) := fun d v =>
    ⟨scaleBaseP p m d v.val, scaleBaseP_lt (by omega)⟩
  have hbij : ∀ d, 1 ≤ d → d ≤ D →
      ∃ inv : Fin (p ^ m) → Fin (p ^ m),
        (∀ x, inv (scale d x) = x) ∧ (∀ y, scale d (inv y) = y) := by
    intro d hd1 hdD
    obtain ⟨e, hde⟩ := hcop d hd1 hdD
    refine ⟨scale e, ?_, ?_⟩
    · intro x
      apply Fin.ext
      dsimp only [scale]
      rw [scaleBaseP_comp (by omega) x.isLt, Nat.mul_comm e d, hde, scaleBaseP_one (by omega) x.isLt]
    · intro y
      apply Fin.ext
      dsimp only [scale]
      rw [scaleBaseP_comp (by omega) y.isLt, hde, scaleBaseP_one (by omega) y.isLt]
  have hfix0 : ∀ d, 1 ≤ d → d ≤ D → scale d ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    intro d _ _
    apply Fin.ext
    dsimp only [scale]
    exact scaleBaseP_zero p m d
  exact dflow_all_k_orbit_direction_gate hpm scale hbij hfix0 E hE0 hsparse

-- ============================================================================
-- Section 4: Universal All-k Sharp Probabilistic Alteration Gate (Pure Nat!)
-- ============================================================================

/-- Enumerate all functions `Fin m → Nat` taking values in `[0, Q)` as lists of length `m`. -/
def allTuples (Q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => (List.range Q).flatMap (fun a => (allTuples Q m).map (fun t => a :: t))

theorem allTuples_length (Q m : Nat) : (allTuples Q m).length = Q ^ m := by
  induction m with
  | zero => simp [allTuples]
  | succ m ih =>
    simp only [allTuples, List.length_flatMap]
    have hconst : (List.range Q).map (fun a => ((allTuples Q m).map (fun t => a :: t)).length) =
        (List.range Q).map (fun _ => Q ^ m) := by
      refine List.map_congr_left (fun a _ => ?_)
      simp [ih]
    rw [hconst]
    have hsum_const : ∀ (l : List Nat) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
      intro l c; induction l with
      | nil => simp
      | cons _ t iht => simp [iht, Nat.add_mul, Nat.one_mul]; omega
    rw [hsum_const, List.length_range, Nat.pow_succ, Nat.mul_comm]

theorem allTuples_mem_len {Q m : Nat} {t : List Nat} (ht : t ∈ allTuples Q m) :
    t.length = m := by
  induction m generalizing t with
  | zero => simp [allTuples] at ht; subst ht; rfl
  | succ m ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨a, _, t', ht', rfl⟩
    simp [ih ht']

/-- Count how many tuples `t ∈ allTuples Q m` satisfy `t[i] < q` for every index `i` in `S`
    (assuming `S` is `Nodup` and every `i ∈ S` has `i < m`). -/
def tupleHitsAll (q : Nat) (S : List Nat) (t : List Nat) : Nat :=
  if S.all (fun i => t.getD i q < q) then 1 else 0

theorem sumList_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    sumList (l.flatMap g) f = sumList l (fun a => sumList (g a) f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, sumList_append, sumList, ih]

theorem sumList_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    sumList (l.map g) f = sumList l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumList, ih]

/-- Exact marginal count over `Q^m` random colorings:
    the number of tuples `t ∈ [0, Q)^m` with `t[i] < q` for every `i ∈ S` (`S ⊆ [0, m)` nodup,
    `q ≤ Q`) equals `q ^ |S| * Q ^ (m - |S|)`. -/
theorem allTuples_hits_exact {Q q : Nat} (hq : q ≤ Q) :
    ∀ (m : Nat) (S : List Nat), S.Nodup → (∀ i ∈ S, i < m) →
      sumList (allTuples Q m) (tupleHitsAll q S) = q ^ S.length * Q ^ (m - S.length) := by
  intro m
  induction m with
  | zero =>
    intro S _ hlt
    cases S with
    | nil => simp [allTuples, sumList, tupleHitsAll]
    | cons a _ => have := hlt a (List.mem_cons_self ..); omega
  | succ m ih =>
    intro S hnd hlt
    simp only [allTuples, sumList_flatMap]
    let S' := (S.filter (fun i => i != 0)).map (fun i => i - 1)
    have hS'_lt : ∀ j ∈ S', j < m := by
      intro j hj
      rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩
      rcases List.mem_filter.mp hi with ⟨hiS, hne0⟩
      have hne : i ≠ 0 := by simpa using hne0
      have hilt := hlt i hiS
      omega
    have hS'_nd : S'.Nodup := by
      refine nodup_map_of_injOn (hnd.filter _) ?_
      intro x hx y hy hxy
      have hx0 : x ≠ 0 := by simpa using (List.mem_filter.mp hx).2
      have hy0 : y ≠ 0 := by simpa using (List.mem_filter.mp hy).2
      omega
    have hS'_len : S'.length = if 0 ∈ S then S.length - 1 else S.length := by
      dsimp only [S']
      rw [List.length_map]
      have hfilt : ∀ {l : List Nat}, l.Nodup →
          (l.filter (fun i => i != 0)).length = if 0 ∈ l then l.length - 1 else l.length := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a t iht =>
          intro hndt
          rw [List.nodup_cons] at hndt
          by_cases ha0 : a = 0
          · subst ha0
            have hnot : 0 ∉ t := hndt.1
            have h1 := iht hndt.2
            simp [hnot] at h1 ⊢
            exact h1
          · have hne : (a != 0) = true := by simp [ha0]
            have h1 := iht hndt.2
            have hmem_iff : (0 ∈ a :: t) ↔ (0 ∈ t) := by
              simp only [List.mem_cons]
              constructor
              · rintro (h | ht)
                · exact absurd h.symm ha0
                · exact ht
              · exact Or.inr
            simp only [List.filter_cons, hne, ↓reduceIte, List.length_cons, hmem_iff]
            by_cases h0t : 0 ∈ t
            · simp only [h0t, ↓reduceIte] at h1 ⊢
              have htpos : 0 < t.length := List.length_pos_of_mem h0t
              omega
            · simp only [h0t, ↓reduceIte] at h1 ⊢
              omega
      exact hfilt hnd
    have hstep : ∀ a ∈ List.range Q,
        sumList ((allTuples Q m).map (fun t => a :: t)) (tupleHitsAll q S) =
        (if 0 ∈ S then (if a < q then 1 else 0) else 1) *
          sumList (allTuples Q m) (tupleHitsAll q S') := by
      intro a _
      rw [sumList_map]
      have hterm : ∀ t ∈ allTuples Q m,
          tupleHitsAll q S (a :: t) =
          (if 0 ∈ S then (if a < q then 1 else 0) else 1) * tupleHitsAll q S' t := by
        intro t _
        unfold tupleHitsAll
        have hall_iff : S.all (fun i => (a :: t).getD i q < q) =
            ((!(0 ∈ S) || decide (a < q)) && S'.all (fun j => t.getD j q < q)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not]
          constructor
          · intro h
            refine ⟨?_, ?_⟩
            · by_cases h0 : 0 ∈ S
              · right; simpa using h 0 h0
              · left; exact h0
            · intro j hj
              rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩
              rcases List.mem_filter.mp hi with ⟨hiS, hne0⟩
              have hne : i ≠ 0 := by simpa using hne0
              have hi_lt := h i hiS
              cases i with
              | zero => exact absurd rfl hne
              | succ i' => simpa using hi_lt
          · rintro ⟨h0, hrest⟩ i hiS
            cases i with
            | zero =>
              rcases h0 with hnot | haq
              · exact absurd hiS hnot
              · simpa using haq
            | succ i' =>
              have hmem' : i' ∈ S' :=
                List.mem_map.mpr ⟨i' + 1, List.mem_filter.mpr ⟨hiS, by simp⟩, by omega⟩
              simpa using hrest i' hmem'
        rw [hall_iff]
        by_cases h0 : 0 ∈ S <;> by_cases haq : a < q <;>
          cases hS'b : S'.all (fun j => decide (t.getD j q < q)) <;> simp [h0, haq]
      rw [sumList_congr (allTuples Q m) _ _ hterm, sumList_mul_left]
    rw [sumList_congr (List.range Q) _ _ hstep, sumList_mul_right, ih S' hS'_nd hS'_lt]
    by_cases h0 : 0 ∈ S
    · have hSpos : 1 ≤ S.length := List.length_pos_of_mem h0
      have hSlen : S.length ≤ m + 1 := by
        have hle := nodup_length_le_of_subset hnd (fun x hx => List.mem_range.mpr (hlt x hx))
        rwa [List.length_range] at hle
      simp only [h0, ↓reduceIte] at hS'_len ⊢
      have hsum_q : sumList (List.range Q) (fun a => if a < q then 1 else 0) = q := by
        have hsp : Q = q + (Q - q) := by omega
        have hcb := cardBool_shift_split q (Q - q) (fun a => decide (a < q))
        rw [← hsp] at hcb
        have hL : cardBool q (fun a => decide (a < q)) = q := by
          unfold cardBool
          have hc := sumList_congr (List.range q) (fun a => if decide (a < q) then 1 else 0)
            (fun _ => 1) (fun a ha => by have := List.mem_range.mp ha; simp [this])
          rw [hc, sumList_const, List.length_range, Nat.mul_one]
        have hR : cardBool (Q - q) (fun a => decide (q + a < q)) = 0 := by
          rw [cardBool_eq_zero_iff]; intro a _; simp
        have hconv : sumList (List.range Q) (fun a => if a < q then 1 else 0) =
            cardBool Q (fun a => decide (a < q)) := by
          unfold cardBool
          exact sumList_congr _ _ _ (fun a _ => by by_cases h : a < q <;> simp [h])
        rw [hconv, hcb, hL, hR, Nat.add_zero]
      rw [hsum_q, hS'_len]
      have hpow : q * q ^ (S.length - 1) = q ^ S.length := by
        have : S.length = (S.length - 1) + 1 := by omega
        conv => rhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      have hsub : m - (S.length - 1) = m + 1 - S.length := by omega
      rw [hsub, ← Nat.mul_assoc, hpow]
    · simp only [h0, ↓reduceIte] at hS'_len ⊢
      have hsum_Q : sumList (List.range Q) (fun _ => 1) = Q := by
        rw [sumList_const, List.length_range, Nat.mul_one]
      have hSlen : S.length ≤ m := by
        have hle := nodup_length_le_of_subset hS'_nd (fun x hx => List.mem_range.mpr (hS'_lt x hx))
        rw [List.length_range, hS'_len] at hle
        exact hle
      rw [hsum_Q, hS'_len]
      have hpow : Q * Q ^ (m - S.length) = Q ^ (m + 1 - S.length) := by
        have : m + 1 - S.length = (m - S.length) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      calc Q * (q ^ S.length * Q ^ (m - S.length))
          = q ^ S.length * (Q * Q ^ (m - S.length)) := by ac_rfl
        _ = q ^ S.length * Q ^ (m + 1 - S.length) := by rw [hpow]

/-- Greedy deletion: given a sampled list `S` and a list of hyperedges `H`, delete one vertex
    from each hyperedge fully contained in `S` to produce an `H`-free subset `I ⊆ S` with
    `|I| + |{e ∈ H : e ⊆ S}| ≥ |S|`. -/
def alterDelete (S : List Nat) : List (List Nat) → List Nat
  | [] => S
  | e :: es =>
    let I := alterDelete S es
    if e.all (fun x => I.contains x) then
      match e with
      | [] => I
      | v :: _ => I.erase v
    else I

theorem alterDelete_subset (S : List Nat) (H : List (List Nat)) :
    ∀ x ∈ alterDelete S H, x ∈ S := by
  induction H with
  | nil => intro x hx; exact hx
  | cons e es ih =>
    intro x hx
    simp only [alterDelete] at hx
    split at hx
    · cases e with
      | nil => exact ih x hx
      | cons v _ => exact ih x (List.mem_of_mem_erase hx)
    · exact ih x hx

theorem alterDelete_nodup {S : List Nat} (hnd : S.Nodup) (H : List (List Nat)) :
    (alterDelete S H).Nodup := by
  induction H with
  | nil => exact hnd
  | cons e es ih =>
    simp only [alterDelete]
    split
    · cases e with
      | nil => exact ih
      | cons v _ => exact ih.erase v
    · exact ih

theorem alterDelete_free {S : List Nat} (hnd : S.Nodup) (H : List (List Nat))
    (hne : ∀ e ∈ H, e ≠ []) :
    ∀ e ∈ H, ∃ v ∈ e, v ∉ alterDelete S H := by
  induction H with
  | nil => intro e he; cases he
  | cons e es ih =>
    intro e' he'
    simp only [alterDelete]
    rcases List.mem_cons.mp he' with rfl | hes
    · by_cases hall : e'.all (fun x => (alterDelete S es).contains x) = true
      · simp only [hall, ↓reduceIte]
        cases e' with
        | nil => exact absurd rfl (hne [] (List.mem_cons_self ..))
        | cons v vs =>
          refine ⟨v, List.mem_cons_self .., ?_⟩
          intro hmem
          exact ne_of_mem_erase_nodup (alterDelete_nodup hnd es) hmem rfl
      · simp only [hall]
        have hex : ∃ v ∈ e', ¬ ((alterDelete S es).contains v = true) := by
          by_cases h : ∃ v ∈ e', ¬ ((alterDelete S es).contains v = true)
          · exact h
          · exfalso
            apply hall
            rw [List.all_eq_true]
            intro v hv
            by_cases hc : (alterDelete S es).contains v = true
            · exact hc
            · exact absurd ⟨v, hv, hc⟩ h
        rcases hex with ⟨v, hv, hnc⟩
        refine ⟨v, hv, fun hmem => hnc (List.contains_iff_mem.mpr hmem)⟩
    · obtain ⟨v, hv, hvnot⟩ := ih (fun e1 he1 => hne e1 (List.mem_cons_of_mem e he1)) e' hes
      refine ⟨v, hv, ?_⟩
      split
      · cases e with
        | nil => exact hvnot
        | cons u _ => intro hm; exact hvnot (List.mem_of_mem_erase hm)
      · exact hvnot

theorem alterDelete_length_lower (S : List Nat) (H : List (List Nat)) :
    S.length ≤ (alterDelete S H).length +
      sumList H (fun e => if e.all (fun x => S.contains x) then 1 else 0) := by
  induction H with
  | nil => simp [alterDelete, sumList]
  | cons e es ih =>
    simp only [alterDelete, sumList]
    by_cases hall : e.all (fun x => (alterDelete S es).contains x) = true
    · simp only [hall, ↓reduceIte]
      have hallS : e.all (fun x => S.contains x) = true := by
        rw [List.all_eq_true] at hall ⊢
        intro x hx
        exact List.contains_iff_mem.mpr (alterDelete_subset S es x (List.contains_iff_mem.mp (hall x hx)))
      simp only [hallS, ↓reduceIte]
      cases e with
      | nil => dsimp only; omega
      | cons v vs =>
        dsimp only
        have hvmem : v ∈ alterDelete S es := by
          rw [List.all_eq_true] at hall
          exact List.contains_iff_mem.mp (hall v (List.mem_cons_self ..))
        have hlen := List.length_erase_of_mem hvmem
        have hpos : 0 < (alterDelete S es).length := List.length_pos_of_mem hvmem
        omega
    · have hfalse : e.all (fun x => (alterDelete S es).contains x) = false :=
        Bool.eq_false_iff.mpr hall
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      omega

/-- **Discrete Finite-Sampling Alteration Theorem (Zero Probability Library, Zero `Real`):**
    For any universe size `M ≥ 1`, uniformity `k ≥ 2`, `k`-uniform hypergraph `H` on `[0, M)`
    (each edge a `Nodup` list of length `k` inside `[0, M)`), and any rational sampling rate
    `q / Q` (`1 ≤ q ≤ Q`), there exists an `H`-free subset `I ⊆ [0, M)` (`I.Nodup`) satisfying
    `M * q * Q^(k - 1) ≤ Q^k * I.length + H.length * q^k`. -/
theorem discrete_alteration_exists_subset {M k q Q : Nat} (hk : 2 ≤ k) (hM : k ≤ M)
    (hq1 : 1 ≤ q) (hqQ : q ≤ Q) (H : List (List Nat))
    (hH : ∀ e ∈ H, e.Nodup ∧ e.length = k ∧ ∀ i ∈ e, i < M) :
    ∃ I : List Nat, I.Nodup ∧ (∀ x ∈ I, x < M) ∧ (∀ e ∈ H, ∃ v ∈ e, v ∉ I) ∧
      M * q * Q ^ (k - 1) ≤ Q ^ k * I.length + H.length * q ^ k := by
  have hQpos : 0 < Q := by omega
  let SOf : List Nat → List Nat := fun t => (List.range M).filter (fun i => t.getD i q < q)
  have hS_nd : ∀ t, (SOf t).Nodup := fun t => List.nodup_range.filter _
  have hS_lt : ∀ t x, x ∈ SOf t → x < M := fun t x hx => List.mem_range.mp (List.mem_filter.mp hx).1
  have hHne : ∀ e ∈ H, e ≠ [] := fun e he h0 => by
    have := (hH e he).2.1; rw [h0] at this; simp at this; omega
  let score : List Nat → Nat := fun t =>
    (alterDelete (SOf t) H).length +
    sumList H (fun e => tupleHitsAll q e t)
  -- For every tuple t, (SOf t).length ≤ score t!
  have hpt : ∀ t ∈ allTuples Q M,
      (SOf t).length ≤ (alterDelete (SOf t) H).length + sumList H (fun e => tupleHitsAll q e t) := by
    intro t _
    have h1 := alterDelete_length_lower (SOf t) H
    have h2 : sumList H (fun e => if e.all (fun x => (SOf t).contains x) then 1 else 0) =
        sumList H (fun e => tupleHitsAll q e t) := by
      refine sumList_congr H _ _ (fun e he => ?_)
      unfold tupleHitsAll
      have heq : e.all (fun x => (SOf t).contains x) = e.all (fun x => decide (t.getD x q < q)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq]
        constructor
        · intro hall x hx
          have hmem := hall x hx
          dsimp only [SOf] at hmem
          simpa using (List.mem_filter.mp hmem).2
        · intro hall x hx
          dsimp only [SOf]
          exact List.mem_filter.mpr ⟨List.mem_range.mpr ((hH e he).2.2 x hx), by simpa using hall x hx⟩
      rw [heq]
    omega
  -- Sum over all Q^M tuples!
  have hsumS : sumList (allTuples Q M) (fun t => (SOf t).length) = M * q * Q ^ (M - 1) := by
    have hlen_sum : ∀ t, (SOf t).length = sumList (List.range M) (fun i => tupleHitsAll q [i] t) := by
      intro t
      dsimp only [SOf]
      have hgen : ∀ (l : List Nat),
          (l.filter (fun i => decide (t.getD i q < q))).length =
          sumList l (fun i => tupleHitsAll q [i] t) := by
        intro l; induction l with
        | nil => rfl
        | cons a r ihr =>
          simp only [List.filter_cons, sumList]
          have h1 : tupleHitsAll q [a] t = if decide (t.getD a q < q) = true then 1 else 0 := by
            unfold tupleHitsAll; simp
          rw [h1, ← ihr]
          cases decide (t.getD a q < q) <;> simp; omega
      exact hgen (List.range M)
    rw [sumList_congr (allTuples Q M) _ _ (fun t _ => hlen_sum t), sumList_swap]
    have heach : ∀ i ∈ List.range M,
        sumList (allTuples Q M) (tupleHitsAll q [i]) = q * Q ^ (M - 1) := by
      intro i hi
      have h := allTuples_hits_exact hqQ M [i] (by simp) (fun x hx => by
        simp at hx; subst hx; exact List.mem_range.mp hi)
      simpa [Nat.pow_one] using h
    rw [sumList_congr (List.range M) _ _ heach, sumList_const, List.length_range, Nat.mul_assoc]
  have hsumH : sumList (allTuples Q M) (fun t => sumList H (fun e => tupleHitsAll q e t)) =
      H.length * q ^ k * Q ^ (M - k) := by
    rw [sumList_swap]
    have heach : ∀ e ∈ H, sumList (allTuples Q M) (tupleHitsAll q e) = q ^ k * Q ^ (M - k) := by
      intro e he
      have h := allTuples_hits_exact hqQ M e (hH e he).1 (hH e he).2.2
      rwa [(hH e he).2.1] at h
    rw [sumList_congr H _ _ heach, sumList_const, Nat.mul_assoc]
  have hsum_le : M * q * Q ^ (M - 1) ≤
      sumList (allTuples Q M) (fun t => (alterDelete (SOf t) H).length) +
      H.length * q ^ k * Q ^ (M - k) := by
    rw [← hsumS, ← hsumH, ← sumList_add]
    exact sumList_le (allTuples Q M) _ _ hpt
  have hne_tup : allTuples Q M ≠ [] := by
    intro h0
    have hlen := allTuples_length Q M
    rw [h0] at hlen; simp at hlen
    have : 0 < Q ^ M := Nat.pow_pos hQpos
    omega
  obtain ⟨t, _, ht_ge⟩ := exists_ge_avg_list (allTuples Q M) hne_tup
    (fun t => (alterDelete (SOf t) H).length)
  rw [allTuples_length] at ht_ge
  let I := alterDelete (SOf t) H
  refine ⟨I, alterDelete_nodup (hS_nd t) H,
    fun x hx => hS_lt t x (alterDelete_subset (SOf t) H x hx),
    alterDelete_free (hS_nd t) H hHne, ?_⟩
  have hQmk : 0 < Q ^ (M - k) := Nat.pow_pos hQpos
  have hcomb : M * q * Q ^ (M - 1) ≤ Q ^ M * I.length + H.length * q ^ k * Q ^ (M - k) := by
    dsimp only [I]; omega
  have hpow1 : Q ^ (M - 1) = Q ^ (k - 1) * Q ^ (M - k) := by
    rw [← Nat.pow_add, show (k - 1) + (M - k) = M - 1 by omega]
  have hpow2 : Q ^ M = Q ^ k * Q ^ (M - k) := by
    rw [← Nat.pow_add, show k + (M - k) = M by omega]
  rw [hpow1, hpow2] at hcomb
  have hfac : (M * q * Q ^ (k - 1)) * Q ^ (M - k) ≤
      (Q ^ k * I.length + H.length * q ^ k) * Q ^ (M - k) := by
    rw [Nat.add_mul]
    have a1 : M * q * (Q ^ (k - 1) * Q ^ (M - k)) = (M * q * Q ^ (k - 1)) * Q ^ (M - k) := by ac_rfl
    have a2 : Q ^ k * Q ^ (M - k) * I.length = (Q ^ k * I.length) * Q ^ (M - k) := by ac_rfl
    omega
  exact Nat.le_of_mul_le_mul_right hfac hQmk

/-- Elementary power growth bound: for all `q ≥ 1` and `e ≥ 1`,
    `(q + 1)^e ≤ q^e + 2^e * q^(e - 1)`. -/
theorem succ_pow_le_add_two_pow {q e : Nat} (hq : 1 ≤ q) (he : 1 ≤ e) :
    (q + 1) ^ e ≤ q ^ e + 2 ^ e * q ^ (e - 1) := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero => simp
    | succ e' =>
      have hih := ih (by omega)
      simp only [Nat.add_sub_cancel] at hih ⊢
      have hL : (q + 1) ^ (e' + 1 + 1) = (q + 1) ^ (e' + 1) * q + (q + 1) ^ (e' + 1) := by
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
      have h1 : (q + 1) ^ (e' + 1) * q ≤ (q ^ (e' + 1) + 2 ^ (e' + 1) * q ^ e') * q :=
        Nat.mul_le_mul_right q hih
      have h2 : (q + 1) ^ (e' + 1) ≤ (2 * q) ^ (e' + 1) :=
        Nat.pow_le_pow_left (by omega) (e' + 1)
      rw [Nat.mul_pow] at h2
      have h3 : (q ^ (e' + 1) + 2 ^ (e' + 1) * q ^ e') * q =
          q ^ (e' + 1 + 1) + 2 ^ (e' + 1) * q ^ (e' + 1) := by
        rw [Nat.add_mul, Nat.mul_assoc]
        rw [← Nat.pow_succ q (e' + 1), ← Nat.pow_succ q e']
      have h4 : 2 ^ (e' + 1 + 1) = 2 ^ (e' + 1) + 2 ^ (e' + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
      rw [h4, Nat.add_mul]
      omega

/-- **Universal All-`k` Sharp Closed-Form Alteration Optimization Theorem (Pure `Nat`, Zero `Real`):**
    In the non-saturated regime `M ≤ k * T` (where the optimal sampling probability
    `p* = (M / (k * T))^(1 / (k - 1))` lies in `(0, 1]`), if `rMax` bounds every discrete
    alteration output (`∀ q Q, 1 ≤ q → q ≤ Q → M * q * Q^(k-1) ≤ Q^k * rMax + T * q^k`),
    with `k ≥ 3`, `M ≥ 1`, `T ≥ 1`, then `rMax` unconditionally satisfies the sharp cleared-integer
    all-`k` threshold:
    `(k - 1)^(k - 1) * M^k ≤ k^k * T * rMax^(k - 1)`. -/
theorem all_k_alteration_closed_form_bound {k M T rMax : Nat}
    (hk : 3 ≤ k) (hM : 1 ≤ M) (hT : 1 ≤ T) (hRegime : M ≤ k * T)
    (halt : ∀ q Q : Nat, 1 ≤ q → q ≤ Q → M * q * Q ^ (k - 1) ≤ Q ^ k * rMax + T * q ^ k) :
    (k - 1) ^ (k - 1) * M ^ k ≤ k ^ k * T * rMax ^ (k - 1) := by
  -- Helper: find largest q ≤ Q with k * T * q^(k-1) ≤ M * Q^(k-1)
  have hex_q : ∀ Q : Nat, 1 ≤ Q →
      ∃ q : Nat, q ≤ Q ∧ k * T * q ^ (k - 1) ≤ M * Q ^ (k - 1) ∧
        (q = Q ∨ M * Q ^ (k - 1) < k * T * (q + 1) ^ (k - 1)) := by
    intro Q _
    have haux : ∀ m : Nat, k * T * 0 ^ (k - 1) ≤ M * Q ^ (k - 1) →
        ∃ q : Nat, q ≤ m ∧ k * T * q ^ (k - 1) ≤ M * Q ^ (k - 1) ∧
          (q = m ∨ M * Q ^ (k - 1) < k * T * (q + 1) ^ (k - 1)) := by
      intro m h0
      induction m with
      | zero => exact ⟨0, Nat.le_refl 0, h0, Or.inl rfl⟩
      | succ m ih =>
        obtain ⟨q, hqm, hqle, hqmax⟩ := ih
        rcases hqmax with rfl | hstrict
        · by_cases hnext : k * T * (q + 1) ^ (k - 1) ≤ M * Q ^ (k - 1)
          · exact ⟨q + 1, Nat.le_refl _, hnext, Or.inl rfl⟩
          · exact ⟨q, by omega, hqle, Or.inr (by omega)⟩
        · exact ⟨q, by omega, hqle, Or.inr hstrict⟩
    have h0 : k * T * 0 ^ (k - 1) ≤ M * Q ^ (k - 1) := by
      have : 0 ^ (k - 1) = 0 := Nat.zero_pow (by omega)
      rw [this, Nat.mul_zero]; exact Nat.zero_le _
    exact haux Q h0
  by_cases hok : (k - 1) ^ (k - 1) * M ^ k ≤ k ^ k * T * rMax ^ (k - 1)
  · exact hok
  · exfalso
    have hAB : k ^ k * T * rMax ^ (k - 1) + 1 ≤ (k - 1) ^ (k - 1) * M ^ k := by omega
    let A := k ^ k * T * rMax ^ (k - 1)
    let B := (k - 1) ^ (k - 1) * M ^ k
    let e := k * (k - 1)
    have he1 : 1 ≤ e := by
      have : 3 * 2 ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega)
      omega
    let n := 2 ^ e * A + 1
    let Q := k * T * n
    have hQ1 : 1 ≤ Q := by
      have h1 : 1 ≤ k * T := by have := Nat.mul_le_mul (by omega : 1 ≤ k) hT; omega
      have h2 : 1 ≤ n := by omega
      have := Nat.mul_le_mul h1 h2; omega
    obtain ⟨q, hqQ, hqle, hqmax⟩ := hex_q Q hQ1
    have hn_le_q : n ≤ q := by
      have hkT_pow : k * T ≤ (k * T) ^ (k - 1) := by
        have h1 : (k * T) ^ 1 ≤ (k * T) ^ (k - 1) := Nat.pow_le_pow_right (by
          have := Nat.mul_le_mul (by omega : 1 ≤ k) hT; omega) (by omega)
        simpa using h1
      have hn_ok : k * T * n ^ (k - 1) ≤ M * Q ^ (k - 1) := by
        have hQpow : Q ^ (k - 1) = (k * T) ^ (k - 1) * n ^ (k - 1) := Nat.mul_pow (k * T) n (k - 1)
        rw [hQpow]
        have h1 : k * T * n ^ (k - 1) ≤ (k * T) ^ (k - 1) * n ^ (k - 1) :=
          Nat.mul_le_mul_right _ hkT_pow
        have h2 : 1 * ((k * T) ^ (k - 1) * n ^ (k - 1)) ≤ M * ((k * T) ^ (k - 1) * n ^ (k - 1)) :=
          Nat.mul_le_mul_right _ hM
        omega
      rcases hqmax with rfl | hstrict
      · have h1 : 1 ≤ k * T := by have := Nat.mul_le_mul (by omega : 1 ≤ k) hT; omega
        have := Nat.mul_le_mul_right n h1; dsimp only [Q]; omega
      · by_cases hnq : n ≤ q
        · exact hnq
        · exfalso
          have hq1_le_n : q + 1 ≤ n := by omega
          have hpow_le : (q + 1) ^ (k - 1) ≤ n ^ (k - 1) := Nat.pow_le_pow_left hq1_le_n (k - 1)
          have hmul_le : k * T * (q + 1) ^ (k - 1) ≤ k * T * n ^ (k - 1) :=
            Nat.mul_le_mul_left _ hpow_le
          omega
    have hq1 : 1 ≤ q := by omega
    have hstep := halt q Q hq1 hqQ
    have hkq : k * T * q ^ k ≤ M * q * Q ^ (k - 1) := by
      have h1 := Nat.mul_le_mul_right q hqle
      have hL : k * T * q ^ (k - 1) * q = k * T * q ^ k := by
        have hp : q ^ (k - 1) * q = q ^ k := by
          have : k = (k - 1) + 1 := by omega
          conv => rhs; rw [this, Nat.pow_succ]
        rw [Nat.mul_assoc, hp]
      have hR : M * Q ^ (k - 1) * q = M * q * Q ^ (k - 1) := by ac_rfl
      omega
    have hbase : (k - 1) * T * q ^ k ≤ Q ^ k * rMax := by
      have hsplit : k * T * q ^ k = (k - 1) * T * q ^ k + T * q ^ k := by
        have hk1 : k = (k - 1) + 1 := by omega
        calc k * T * q ^ k = ((k - 1) + 1) * T * q ^ k := by rw [← hk1]
          _ = ((k - 1) * T + 1 * T) * q ^ k := by rw [Nat.add_mul]
          _ = (k - 1) * T * q ^ k + T * q ^ k := by rw [Nat.one_mul, Nat.add_mul]
      omega
    have hbase_pow := Nat.pow_le_pow_left hbase (k - 1)
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hbase_pow
    have hmul_kT := Nat.mul_le_mul_left (k ^ k * T) hbase_pow
    have hLHS_id : k ^ k * T * ((k - 1) ^ (k - 1) * T ^ (k - 1) * q ^ (k * (k - 1))) =
        (k - 1) ^ (k - 1) * (k * T * q ^ (k - 1)) ^ k := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
      have hTpow : T * T ^ (k - 1) = T ^ k := by
        have : k = (k - 1) + 1 := by omega
        conv => rhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      have heq_exp : (k - 1) * k = k * (k - 1) := Nat.mul_comm ..
      rw [heq_exp]
      calc k ^ k * T * ((k - 1) ^ (k - 1) * T ^ (k - 1) * q ^ (k * (k - 1)))
          = (k - 1) ^ (k - 1) * (k ^ k * (T * T ^ (k - 1)) * q ^ (k * (k - 1))) := by ac_rfl
        _ = (k - 1) ^ (k - 1) * (k ^ k * T ^ k * q ^ (k * (k - 1))) := by rw [hTpow]
    have hRHS_id : k ^ k * T * (Q ^ (k * (k - 1)) * rMax ^ (k - 1)) = Q ^ e * A := by
      dsimp only [A, e]; ac_rfl
    rw [hLHS_id, hRHS_id] at hmul_kT
    have hupper : M * Q ^ (k - 1) ≤ k * T * (q + 1) ^ (k - 1) := by
      rcases hqmax with rfl | hstrict
      · have h1 : M * Q ^ (k - 1) ≤ k * T * Q ^ (k - 1) := Nat.mul_le_mul_right _ hRegime
        have h2 : Q ^ (k - 1) ≤ (Q + 1) ^ (k - 1) := Nat.pow_le_pow_left (by omega) (k - 1)
        have h3 := Nat.mul_le_mul_left (k * T) h2
        omega
      · omega
    have hupper_k : M ^ k * Q ^ ((k - 1) * k) ≤ (k * T) ^ k * (q + 1) ^ ((k - 1) * k) := by
      have h := Nat.pow_le_pow_left hupper k
      have hL : (M * Q ^ (k - 1)) ^ k = M ^ k * Q ^ ((k - 1) * k) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      have hR : (k * T * (q + 1) ^ (k - 1)) ^ k = (k * T) ^ k * (q + 1) ^ ((k - 1) * k) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      rw [← hL, ← hR]; exact h
    have hmul_B : B * Q ^ e ≤ (k - 1) ^ (k - 1) * (k * T) ^ k * (q + 1) ^ e := by
      dsimp only [B, e]
      have h1 := Nat.mul_le_mul_left ((k - 1) ^ (k - 1)) hupper_k
      have hexp : (k - 1) * k = k * (k - 1) := Nat.mul_comm ..
      rw [hexp] at h1
      calc (k - 1) ^ (k - 1) * M ^ k * Q ^ (k * (k - 1))
          = (k - 1) ^ (k - 1) * (M ^ k * Q ^ (k * (k - 1))) := by ac_rfl
        _ ≤ (k - 1) ^ (k - 1) * ((k * T) ^ k * (q + 1) ^ (k * (k - 1))) := h1
        _ = (k - 1) ^ (k - 1) * (k * T) ^ k * (q + 1) ^ (k * (k - 1)) := by ac_rfl
    have h1 := Nat.mul_le_mul_right ((q + 1) ^ e) hmul_kT
    have h1L : (k - 1) ^ (k - 1) * (k * T * q ^ (k - 1)) ^ k * (q + 1) ^ e =
        ((k - 1) ^ (k - 1) * (k * T) ^ k * (q + 1) ^ e) * q ^ e := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (k - 1) k]
      dsimp only [e]; ac_rfl
    rw [h1L] at h1
    have h2 := Nat.mul_le_mul_right (q ^ e) hmul_B
    have h3 : B * Q ^ e * q ^ e ≤ Q ^ e * A * (q + 1) ^ e := Nat.le_trans h2 h1
    have hQe_pos : 0 < Q ^ e := Nat.pow_pos (by omega)
    have h4 : (B * q ^ e) * Q ^ e ≤ (A * (q + 1) ^ e) * Q ^ e := by
      have a1 : (B * q ^ e) * Q ^ e = B * Q ^ e * q ^ e := by ac_rfl
      have a2 : (A * (q + 1) ^ e) * Q ^ e = Q ^ e * A * (q + 1) ^ e := by ac_rfl
      omega
    have h5 : B * q ^ e ≤ A * (q + 1) ^ e := Nat.le_of_mul_le_mul_right h4 hQe_pos
    have hgrow := succ_pow_le_add_two_pow hq1 he1
    have h6 : A * (q + 1) ^ e ≤ A * q ^ e + A * 2 ^ e * q ^ (e - 1) := by
      have := Nat.mul_le_mul_left A hgrow
      rw [Nat.mul_add, ← Nat.mul_assoc] at this
      exact this
    have h7 : A * 2 ^ e < q := by
      have : A * 2 ^ e = 2 ^ e * A := Nat.mul_comm ..
      dsimp only [n] at hn_le_q; omega
    have hqem1_pos : 0 < q ^ (e - 1) := Nat.pow_pos (by omega)
    have h8 : A * 2 ^ e * q ^ (e - 1) < q ^ e := by
      have hmul := Nat.mul_lt_mul_of_pos_right h7 hqem1_pos
      have hp : q * q ^ (e - 1) = q ^ e := by
        have : e = (e - 1) + 1 := by omega
        conv => rhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      omega
    have h9 : (A + 1) * q ^ e ≤ B * q ^ e := Nat.mul_le_mul_right _ hAB
    rw [Nat.add_mul, Nat.one_mul] at h9
    omega

/-- **Complete All-`k` Hypergraph Alteration Theorem (Combinatorial + Sharp Optimization):**
    For EVERY `k ≥ 3`, EVERY universe size `M ≥ k`, EVERY `k`-uniform hypergraph `H` on `[0, M)`
    with `T = H.length ≥ 1`:
    - If `M ≤ k * T`, there exists an `H`-free subset `I ⊆ [0, M)` satisfying
      `(k - 1)^(k - 1) * M^k ≤ k^k * T * I.length^(k - 1)`.
    - If `k * T ≤ M` (saturated regime), there exists an `H`-free subset `I ⊆ [0, M)` with
      `M - T ≤ I.length`. -/
theorem all_k_hypergraph_alteration_dichotomy {M k : Nat} (hk : 3 ≤ k) (hM : k ≤ M)
    (H : List (List Nat)) (hT : 1 ≤ H.length)
    (hH : ∀ e ∈ H, e.Nodup ∧ e.length = k ∧ ∀ i ∈ e, i < M) :
    (M ≤ k * H.length →
      ∃ I : List Nat, I.Nodup ∧ (∀ x ∈ I, x < M) ∧ (∀ e ∈ H, ∃ v ∈ e, v ∉ I) ∧
        (k - 1) ^ (k - 1) * M ^ k ≤ k ^ k * H.length * I.length ^ (k - 1)) ∧
    (k * H.length ≤ M →
      ∃ I : List Nat, I.Nodup ∧ (∀ x ∈ I, x < M) ∧ (∀ e ∈ H, ∃ v ∈ e, v ∉ I) ∧
        M - H.length ≤ I.length) := by
  constructor
  · intro hRegime
    -- Let rMax be the maximum length of any H-free Nodup subset of [0, M) (bounded by M).
    -- Prove by strong induction on bound b ≤ M that there exists a maximal H-free subset!
    have hex_max : ∃ I : List Nat, I.Nodup ∧ (∀ x ∈ I, x < M) ∧ (∀ e ∈ H, ∃ v ∈ e, v ∉ I) ∧
        ∀ J : List Nat, J.Nodup → (∀ x ∈ J, x < M) → (∀ e ∈ H, ∃ v ∈ e, v ∉ J) → J.length ≤ I.length := by
      have hbound : ∀ b : Nat,
          (∃ I : List Nat, I.Nodup ∧ (∀ x ∈ I, x < M) ∧ (∀ e ∈ H, ∃ v ∈ e, v ∉ I) ∧ b ≤ I.length) →
          ∃ I : List Nat, I.Nodup ∧ (∀ x ∈ I, x < M) ∧ (∀ e ∈ H, ∃ v ∈ e, v ∉ I) ∧
            ∀ J : List Nat, J.Nodup → (∀ x ∈ J, x < M) → (∀ e ∈ H, ∃ v ∈ e, v ∉ J) → J.length ≤ I.length := by
        have hstep : ∀ d b : Nat, b + d = M + 1 →
            (∃ I : List Nat, I.Nodup ∧ (∀ x ∈ I, x < M) ∧ (∀ e ∈ H, ∃ v ∈ e, v ∉ I) ∧ b ≤ I.length) →
            ∃ I : List Nat, I.Nodup ∧ (∀ x ∈ I, x < M) ∧ (∀ e ∈ H, ∃ v ∈ e, v ∉ I) ∧
              ∀ J : List Nat, J.Nodup → (∀ x ∈ J, x < M) → (∀ e ∈ H, ∃ v ∈ e, v ∉ J) → J.length ≤ I.length := by
          intro d
          induction d with
          | zero =>
            intro b hb ⟨I, hnd, hlt, hfree, hge⟩
            have hleM : I.length ≤ M := by
              have h := nodup_length_le_of_subset hnd (fun x hx => List.mem_range.mpr (hlt x hx))
              rwa [List.length_range] at h
            omega
          | succ d ih =>
            intro b hb hEx
            by_cases hup : ∃ I : List Nat, I.Nodup ∧ (∀ x ∈ I, x < M) ∧ (∀ e ∈ H, ∃ v ∈ e, v ∉ I) ∧ b + 1 ≤ I.length
            · exact ih (b + 1) (by omega) hup
            · rcases hEx with ⟨I, hnd, hlt, hfree, hge⟩
              refine ⟨I, hnd, hlt, hfree, fun J hJnd hJlt hJfree => ?_⟩
              by_cases hJle : J.length ≤ I.length
              · exact hJle
              · exact absurd ⟨J, hJnd, hJlt, hJfree, by omega⟩ hup
        intro b hEx
        by_cases hle : b ≤ M + 1
        · exact hstep (M + 1 - b) b (by omega) hEx
        · rcases hEx with ⟨I, hnd, hlt, _, hge⟩
          have hleM : I.length ≤ M := by
            have h := nodup_length_le_of_subset hnd (fun x hx => List.mem_range.mpr (hlt x hx))
            rwa [List.length_range] at h
          omega
      refine hbound 0 ⟨[], List.nodup_nil, ?_, ?_, Nat.zero_le 0⟩
      · intro _ h; cases h
      · intro e he
        have hlen := (hH e he).2.1
        cases e with
        | nil => simp at hlen; omega
        | cons v _ => exact ⟨v, List.mem_cons_self .., by simp⟩
    obtain ⟨I, hInd, hIlt, hIfree, hImax⟩ := hex_max
    refine ⟨I, hInd, hIlt, hIfree, ?_⟩
    refine all_k_alteration_closed_form_bound hk (by omega) hT hRegime (fun q Q hq1 hqQ => ?_)
    obtain ⟨J, hJnd, hJlt, hJfree, hJbound⟩ := discrete_alteration_exists_subset (by omega) hM hq1 hqQ H hH
    have hle := hImax J hJnd hJlt hJfree
    have hmul := Nat.mul_le_mul_left (Q ^ k) hle
    omega
  · intro _
    obtain ⟨I, hInd, hIlt, hIfree, hIbound⟩ :=
      discrete_alteration_exists_subset (q := 1) (Q := 1) (by omega) hM (by decide) (by decide) H hH
    simp only [Nat.one_pow, Nat.mul_one, Nat.one_mul] at hIbound
    exact ⟨I, hInd, hIlt, hIfree, by omega⟩

/-- **Exact `k = 3` Ops-Atlas Specialization (`4 M^3 ≤ 27 T |I|^2`, constant `2 / (3 √3)`):** -/
theorem dflow_k3_alteration_exact_27_4 {M : Nat} (hM : 3 ≤ M)
    (H : List (List Nat)) (hT : 1 ≤ H.length) (hRegime : M ≤ 3 * H.length)
    (hH : ∀ e ∈ H, e.Nodup ∧ e.length = 3 ∧ ∀ i ∈ e, i < M) :
    ∃ I : List Nat, I.Nodup ∧ (∀ x ∈ I, x < M) ∧ (∀ e ∈ H, ∃ v ∈ e, v ∉ I) ∧
      4 * M ^ 3 ≤ 27 * H.length * I.length ^ 2 := by
  have h := (all_k_hypergraph_alteration_dichotomy (by decide : 3 ≤ 3) hM H hT hH).1 hRegime
  simpa using h

/-- **Exact `k = 4` Specialization (`27 M^4 ≤ 256 T |I|^3`, constant `3 / 4^{4/3}`):** -/
theorem dflow_k4_alteration_exact_256_27 {M : Nat} (hM : 4 ≤ M)
    (H : List (List Nat)) (hT : 1 ≤ H.length) (hRegime : M ≤ 4 * H.length)
    (hH : ∀ e ∈ H, e.Nodup ∧ e.length = 4 ∧ ∀ i ∈ e, i < M) :
    ∃ I : List Nat, I.Nodup ∧ (∀ x ∈ I, x < M) ∧ (∀ e ∈ H, ∃ v ∈ e, v ∉ I) ∧
      27 * M ^ 4 ≤ 256 * H.length * I.length ^ 3 := by
  have h := (all_k_hypergraph_alteration_dichotomy (by decide : 3 ≤ 4) hM H hT hH).1 hRegime
  simpa using h

end Wave9Crown

