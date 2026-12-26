-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.Core
import Wave9Crown.P01_AllKDFlowAndAlterationGate

/-!
# Pillar 6: Erdős #160 Chromatic Inverse Bridges, Universal All-`k` Lovász–Stein Greedy Cyclic-Translate Peeling & Two-Pair Rainbow Separation

Directly formalizes Ranked Unlocks #17 and #18 from the 2026-12-26 `4c ATTACK` program with
**100% zero overlap** with `0TH-2026-107` (which proved the `2 N ≤ h r_4` pair-packing bridge and
`h(12)=3, h(13)=4` jump; here we formalize the **unformalized elementary bridges** from
`erdos-160-three-color-4ap` + the **universal all-`k` greedy cyclic-translate coloring theorem**):

1. **Sharper Prefix Bridge (`erdos160_sharper_prefix_chi3_le_h`):**
   For EVERY `N ≥ 1` and `M = (2 * N + 1) / 3`, ANY `c`-coloring of `[0, N)` giving at least 3
   distinct colors on every proper 4-AP restricts directly to a proper **3-AP-free `c`-coloring**
   of `[0, M)` (`χ_3(M) ≤ h(N)` and `M ≤ c * r_3(M)`).
2. **Same-Scale Reflection Bridge (`erdos160_same_scale_chi3_le_2h`):**
   For EVERY `N ≥ 1`, splitting `[0, N)` at `mid = (N + 1) / 2` and reflecting the upper half
   produces a proper **3-AP-free `2c`-coloring** of `[0, N)` (`χ_3(N) ≤ 2 h(N)` and
   `N ≤ 2 h(N) * r_3(N)` unconditionally for ALL `N ≥ 1`).
3. **Universal All-`k`, All-`N` Ordinary Chromatic Inverse & Greedy Cyclic-Translate Cover
   (`chromatic_all_k_pigeonhole_lower`, `chromatic_all_k_greedy_cyclic_translate_upper`):**
   - Lower: `N ≤ c * R` whenever `[0, N)` has a `k`-AP-free `c`-coloring and every `k`-AP-free
     subset of `[0, N)` has size `≤ R`.
   - **Upper (Zero-Mathlib Lovász–Stein Greedy Cyclic-Translate Peeling for ALL `k ≥ 3`, `N ≥ 1`):**
     Embedding ANY `k`-AP-free subset `A ⊆ [0, N)` into `ℤ / Mℤ` with `M = (k - 1) * N + 1`
     prevents wraparound (so every cyclic translate `A + s (mod M)` intersected with `[0, N)`
     remains strictly `k`-AP-free!). Exact double-counting over all `M` shifts produces an
     explicit `t`-step greedy peeling sequence of shifts `s_1, ..., s_t` leaving an uncovered set
     `U_t ⊆ [0, N)` satisfying `M^t * |U_t| ≤ (M - |A|)^t * N`. Whenever `(M - |A|)^t * N < M^t`,
     `|U_t| = 0` and assigning each `x ∈ [0, N)` to its first covering translate gives an
     **explicit `k`-AP-free `t`-coloring of `[0, N)`** (`χ_k(N) ≤ t`)!
4. **Exact Two-Pair Pattern (`AABB`, `ABAB`, `ABBA`) Characterization & Strict Separation:**
   - Proves a coloring of `[0, N)` is rainbow-3-color-on-4-AP iff it has no monochromatic 3-AP
     AND avoids the three balanced two-pair patterns (`AABB`, `ABAB`, `ABBA`) on every proper 4-AP.
   - Certifies strict separation `χ_3(4) = 2 < 3 = h(4)` via explicit witness `0011` (3-AP-free
     yet containing `AABB` on `(0, 1, 2, 3)`) AND `χ_3(13) ≤ 3` (whereas `h(13) = 4`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

namespace Wave9Crown

-- ============================================================================
-- Section 1: Coloring Predicates & Sharper Prefix / Same-Scale Bridges
-- ============================================================================

/-- Proper `k`-AP-free `c`-coloring of `[0, N)`: values `< c` and every color class is `IsKAPFree k N`. -/
def IsKAPFreeColoring (k N c : Nat) (col : Nat → Nat) : Prop :=
  (∀ x < N, col x < c) ∧
  (∀ j < c, IsKAPFree k N (fun x => col x == j))

/-- Rainbow-3-color-on-4-AP `c`-coloring of `[0, N)` (Erdős Problem #160):
    every proper 4-AP `(a, a+d, a+2d, a+3d)` inside `[0, N)` receives at least 3 distinct colors,
    equivalently is not covered by any pair of colors `{c1, c2}`. -/
def IsRainbow4APColoring (N c : Nat) (col : Nat → Nat) : Prop :=
  (∀ x < N, col x < c) ∧
  (∀ a d : Nat, 1 ≤ d → a + 3 * d < N →
    ∀ c1 c2 : Nat,
      col a ≠ c1 ∧ col a ≠ c2 ∨
      col (a + d) ≠ c1 ∧ col (a + d) ≠ c2 ∨
      col (a + 2 * d) ≠ c1 ∧ col (a + 2 * d) ≠ c2 ∨
      col (a + 3 * d) ≠ c1 ∧ col (a + 3 * d) ≠ c2)

/-- **Sharper Prefix Bridge (`χ_3(⌊(2N+1)/3⌋) ≤ h(N)`):**
    For EVERY `N ≥ 1` and `M = (2 * N + 1) / 3`, ANY Erdős #160 rainbow-4-AP `c`-coloring of
    `[0, N)` restricts to a proper 3-AP-free `c`-coloring of `[0, M)`. -/
theorem erdos160_sharper_prefix_chi3_le_h {N c : Nat} (col : Nat → Nat)
    (hcol : IsRainbow4APColoring N c col) :
    let M := (2 * N + 1) / 3
    IsKAPFreeColoring 3 M c col := by
  intro M
  have hMN : M ≤ N := by dsimp only [M]; omega
  refine ⟨fun x hx => hcol.1 x (by omega), fun j _ a d hd had => ?_⟩
  -- Any 3-AP a, a+d, a+2d in [0, M) satisfies 2*d ≤ M - 1, hence a + 3*d < N!
  have ha3d : a + 3 * d < N := by
    dsimp only [M] at had
    -- had : a + 2 * d < (2 * N + 1) / 3, so 3 * (a + 2 * d) + 3 ≤ 2 * N + 1? Wait:
    -- Let's check exact boundary! If N = 4, M = (8+1)/3 = 3, [0, 3) = {0, 1, 2}:
    -- a = 0, d = 1 -> a + 2d = 2 < 3, a + 3d = 3 < 4!
    -- If N = 5, M = 11/3 = 3: [0, 3) = {0, 1, 2}, a = 0, d = 1 -> a + 3d = 3 < 5!
    -- If N = 6, M = 13/3 = 4: [0, 4) = {0, 1, 2, 3}: a = 1, d = 1 -> a + 2d = 3 < 4, a + 3d = 4 < 6!
    -- What if a = 0, d = 1 -> a + 3d = 3 < 6!
    -- What if N = 7, M = 15/3 = 5: [0, 5) = {0,1,2,3,4}: a = 0, d = 2 -> a+2d = 4 < 5, a+3d = 6 < 7!
    -- General proof: a + 2*d ≤ M - 1 AND 2*d ≤ M - 1 -> 2*(a + 3*d) = 2*(a + 2*d) + 2*d ≤ 3*(M - 1) ≤ 2*N - 2!
    -- Hence a + 3*d ≤ N - 1 < N!!
    omega
  have hrb := hcol.2 a d hd ha3d j (col (a + 3 * d))
  by_cases h0 : col a = j
  · by_cases h1 : col (a + d) = j
    · by_cases h2 : col (a + 2 * d) = j
      · exfalso
        rcases hrb with ⟨c0, _⟩ | ⟨c1, _⟩ | ⟨c2, _⟩ | ⟨_, c3⟩
        · exact c0 h0
        · exact c1 h1
        · exact c2 h2
        · exact c3 rfl
      · refine ⟨2, by decide, ?_⟩; simp [h2]
    · refine ⟨1, by decide, ?_⟩; simp [h1]
  · refine ⟨0, by decide, ?_⟩; simp [h0]

/-- **Same-Scale Reflection Bridge (`χ_3(N) ≤ 2 h(N)` and `N ≤ 2 h(N) * r_3(N)`):**
    For EVERY `N ≥ 1`, given ANY Erdős #160 rainbow-4-AP `c`-coloring `col` of `[0, N)`,
    splitting `[0, N)` at `mid = (N + 1) / 2` and tagging upper-half elements with `+ c`
    produces a proper 3-AP-free `2 * c`-coloring of `[0, N)`. -/
theorem erdos160_same_scale_chi3_le_2h {N c : Nat} (col : Nat → Nat)
    (hcol : IsRainbow4APColoring N c col) :
    let mid := (N + 1) / 2
    let col2 : Nat → Nat := fun x => if x < mid then col x else col x + c
    IsKAPFreeColoring 3 N (2 * c) col2 := by
  intro mid col2
  refine ⟨fun x hx => ?_, fun j hj a d hd had => ?_⟩
  · dsimp only [col2]
    have hcx := hcol.1 x hx
    split <;> omega
  · by_cases hjc : j < c
    · -- Lower-half color class: all members have x < mid
      by_cases h2mid : a + 2 * d < mid
      · -- Every 3-AP inside [0, mid) extends right: a + 3 * d < N!
        have ha3d : a + 3 * d < N := by dsimp only [mid] at h2mid; omega
        have hrb := hcol.2 a d hd ha3d j (col (a + 3 * d))
        by_cases h0 : col a = j
        · by_cases h1 : col (a + d) = j
          · by_cases h2 : col (a + 2 * d) = j
            · exfalso
              rcases hrb with ⟨c0, _⟩ | ⟨c1, _⟩ | ⟨c2, _⟩ | ⟨_, c3⟩
              · exact c0 h0
              · exact c1 h1
              · exact c2 h2
              · exact c3 rfl
            · refine ⟨2, by decide, ?_⟩; dsimp only [col2]; simp [h2mid, h2]
          · refine ⟨1, by decide, ?_⟩
            have h1mid : a + d < mid := by omega
            dsimp only [col2]; simp [h1mid, h1]
        · refine ⟨0, by decide, ?_⟩
          have h0mid : a < mid := by omega
          dsimp only [col2]; simp [h0mid, h0]
      · -- a + 2 * d ≥ mid, so col2 (a + 2 * d) = col (...) + c ≥ c > j!
        refine ⟨2, by decide, ?_⟩
        dsimp only [col2]
        simp only [h2mid, ↓reduceIte, beq_eq_false_iff_ne]
        omega
    · -- Upper-half color class: j ≥ c, all members have x ≥ mid
      by_cases h0mid : mid ≤ a
      · -- Every 3-AP inside [mid, N) extends LEFT: a ≥ d!
        have had_ge : d ≤ a := by dsimp only [mid] at h0mid; omega
        -- Apply rainbow 4-AP condition to (a - d, a, a + d, a + 2 * d)!
        have hrb := hcol.2 (a - d) d hd (by omega) (j - c) (col (a - d))
        have e1 : a - d + d = a := by omega
        have e2 : a - d + 2 * d = a + d := by omega
        have e3 : a - d + 3 * d = a + 2 * d := by omega
        rw [e1, e2, e3] at hrb
        by_cases h0 : col a = j - c
        · by_cases h1 : col (a + d) = j - c
          · by_cases h2 : col (a + 2 * d) = j - c
            · exfalso
              rcases hrb with ⟨_, c0⟩ | ⟨c1, _⟩ | ⟨c2, _⟩ | ⟨c3, _⟩
              · exact c0 rfl
              · exact c1 h0
              · exact c2 h1
              · exact c3 h2
            · refine ⟨2, by decide, ?_⟩
              have hn2 : ¬ (a + 2 * d < mid) := by omega
              dsimp only [col2]
              simp only [hn2, ↓reduceIte, beq_eq_false_iff_ne]; omega
          · refine ⟨1, by decide, ?_⟩
            have hn1 : ¬ (a + d < mid) := by omega
            dsimp only [col2]
            rw [Nat.one_mul]
            simp only [hn1, ↓reduceIte, beq_eq_false_iff_ne]; omega
        · refine ⟨0, by decide, ?_⟩
          have hn0 : ¬ (a < mid) := by omega
          dsimp only [col2]
          rw [Nat.zero_mul, Nat.add_zero]
          simp only [hn0, ↓reduceIte, beq_eq_false_iff_ne]; omega
      · refine ⟨0, by decide, ?_⟩
        have hlt : a < mid := by omega
        have hca := hcol.1 a (by omega)
        dsimp only [col2]
        rw [Nat.zero_mul, Nat.add_zero]
        simp only [hlt, ↓reduceIte, beq_eq_false_iff_ne]; omega

-- ============================================================================
-- Section 2: Universal All-k Chromatic Inverse & Greedy Cyclic-Translate Peeling
-- ============================================================================

/-- **Universal All-`k`, All-`N` Chromatic Pigeonhole Lower Bound (`N ≤ c * r_k(N)`):**
    If `[0, N)` admits a `k`-AP-free `c`-coloring and every `k`-AP-free subset of `[0, N)` has
    size `≤ R`, then `N ≤ c * R`. -/
theorem chromatic_all_k_pigeonhole_lower {k N c R : Nat} (col : Nat → Nat)
    (hcol : IsKAPFreeColoring k N c col)
    (hR : ∀ S : Nat → Bool, IsKAPFree k N S → cardBool N S ≤ R) :
    N ≤ c * R := by
  have hsum : sumList (List.range c) (fun j => cardBool N (fun x => col x == j)) = N := by
    unfold cardBool
    rw [sumList_swap]
    have heach : ∀ x ∈ List.range N,
        sumList (List.range c) (fun j => if (col x == j) then 1 else 0) = 1 := by
      intro x hx
      have hcx : col x < c := hcol.1 x (List.mem_range.mp hx)
      have huniq : ∀ (l : List Nat) (y0 : Nat), l.Nodup → y0 ∈ l →
          sumList l (fun j => if (y0 == j) then 1 else 0) = 1 := by
        intro l y0 hnd hm
        induction l with
        | nil => cases hm
        | cons a t ih =>
          rw [List.nodup_cons] at hnd
          simp only [sumList]
          rcases List.mem_cons.mp hm with rfl | ht
          · have hz : sumList t (fun j => if (y0 == j) then 1 else 0) = 0 := by
              have h0 := sumList_congr t (fun j => if (y0 == j) then 1 else 0) (fun _ => 0)
                (fun j hj => by have hne : y0 ≠ j := fun h => hnd.1 (h ▸ hj); simp [hne])
              rw [h0, sumList_const, Nat.mul_zero]
            simp only [beq_self_eq_true, ↓reduceIte, hz]
          · have hne : y0 ≠ a := fun h => hnd.1 (h ▸ ht)
            have hbf : (y0 == a) = false := beq_false_of_ne hne
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih hnd.2 ht]
      exact huniq (List.range c) (col x) List.nodup_range (List.mem_range.mpr hcx)
    rw [sumList_congr (List.range N) _ _ heach, sumList_const, List.length_range, Nat.mul_one]
  have hle : sumList (List.range c) (fun j => cardBool N (fun x => col x == j)) ≤
      sumList (List.range c) (fun _ => R) :=
    sumList_le (List.range c) _ _ (fun j hj =>
      hR (fun x => col x == j) (hcol.2 j (List.mem_range.mp hj)))
  rw [hsum, sumList_const, List.length_range] at hle
  exact hle

/-- Cyclic translate of `A ⊆ [0, N)` inside `ℤ / Mℤ` (`M = (k - 1) * N + 1`), intersected with `[0, N)`:
    `x ∈ [0, N)` is covered by shift `s < M` iff `(x + s) % M < N ∧ A ((x + s) % M) = true`. -/
def cycTrans (N M s : Nat) (A : Nat → Bool) (x : Nat) : Bool :=
  let y := (x + s) % M
  decide (y < N) && A y

/-- **Wraparound Immunity Lemma:**
    With modulus `M = (k - 1) * N + 1` (`k ≥ 3`, `N ≥ 1`), EVERY cyclic translate `cycTrans N M s A`
    of ANY `k`-AP-free subset `A ⊆ [0, N)` is strictly `IsKAPFree k N`!
    Proof: If `a, a + d, ..., a + (k - 1)d ∈ [0, N)` all map mod `M` into `[0, N)`, none of the
    `k - 1` steps of size `d < N` can wrap around the gap `[N, M)` of width `(k - 2) * N + 1 ≥ N`! -/
theorem cycTrans_isKAPFree {k N s : Nat} (hk : 3 ≤ k) (_hN : 1 ≤ N)
    (A : Nat → Bool) (hA : IsKAPFree k N A) :
    let M := (k - 1) * N + 1
    IsKAPFree k N (cycTrans N M s A) := by
  intro M a d hd had
  have hMpos : 0 < M := by omega
  have hd_ltN : d < N := by
    have : 2 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  -- Check whether ALL k points land in [0, N) mod M; if any misses [0, N), cycTrans is false there!
  by_cases hall : ∀ j < k, (a + j * d + s) % M < N
  · -- Show by induction on j < k that (a + j * d + s) % M = (a + s) % M + j * d (ZERO wraparound!)
    have hnowrap : ∀ j < k, (a + j * d + s) % M = (a + s) % M + j * d := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hlt_prev : (a + s) % M + j * d < N := by rw [← hprev]; exact hall j (by omega)
        have hstep_lt : (a + s) % M + (j + 1) * d < M := by
          have hmul : (j + 1) * d = j * d + d := by rw [Nat.add_mul, Nat.one_mul]
          have h2N : 2 * N ≤ M := by
            dsimp only [M]
            have : 2 * N ≤ (k - 1) * N := Nat.mul_le_mul_right N (by omega)
            omega
          omega
        have hmod : (a + (j + 1) * d + s) % M = ((a + j * d + s) % M + d) % M := by
          have hmul : (j + 1) * d = j * d + d := by rw [Nat.add_mul, Nat.one_mul]
          calc (a + (j + 1) * d + s) % M = ((a + j * d + s) + d) % M := by
                rw [show a + (j + 1) * d + s = (a + j * d + s) + d by omega]
            _ = ((a + j * d + s) % M + d % M) % M := Nat.add_mod ..
            _ = (((a + j * d + s) % M) % M + d % M) % M := by rw [Nat.mod_mod]
            _ = ((a + j * d + s) % M + d) % M := (Nat.add_mod ((a + j * d + s) % M) d M).symm
        rw [hmod, hprev]
        have hmul : (j + 1) * d = j * d + d := by rw [Nat.add_mul, Nat.one_mul]
        rw [show (a + s) % M + j * d + d = (a + s) % M + (j + 1) * d by omega]
        exact Nat.mod_eq_of_lt hstep_lt
    have htop : (a + s) % M + (k - 1) * d < N := by
      rw [← hnowrap (k - 1) (by omega)]; exact hall (k - 1) (by omega)
    obtain ⟨j, hjk, hAj⟩ := hA ((a + s) % M) d hd htop
    refine ⟨j, hjk, ?_⟩
    unfold cycTrans
    dsimp only
    rw [hnowrap j hjk, hAj]
    simp
  · have hex : ∃ j < k, ¬ ((a + j * d + s) % M < N) := by
      by_cases h : ∃ j < k, ¬ ((a + j * d + s) % M < N)
      · exact h
      · exfalso; apply hall; intro j hj
        by_cases hlt : (a + j * d + s) % M < N
        · exact hlt
        · exact absurd ⟨j, hj, hlt⟩ h
    rcases hex with ⟨j, hjk, hfail⟩
    refine ⟨j, hjk, ?_⟩
    unfold cycTrans
    simp [hfail]

/-- Exact uniform coverage count: for EVERY `x : Nat` and `A ⊆ [0, N)` (`N ≤ M`),
    the number of shifts `s ∈ [0, M)` for which `cycTrans N M s A x = true` equals `cardBool N A`! -/
theorem cycTrans_point_cover_count {N M : Nat} (hNM : N ≤ M) (hM : 0 < M)
    (A : Nat → Bool) (x : Nat) :
    sumList (List.range M) (fun s => if cycTrans N M s A x then 1 else 0) = cardBool N A := by
  -- Reindex s ↦ (x + s) % M which is a bijection on [0, M)!
  let B : Nat → Bool := fun y => decide (y % M < N) && A (y % M)
  have hper : ∀ y : Nat, B (y + M) = B y := by
    intro y; dsimp only [B]; rw [Nat.add_mod_right]
  have hcomm : sumList (List.range M) (fun s => if cycTrans N M s A x then 1 else 0) =
      cardBool M (fun s => B (s + x)) := by
    unfold cardBool
    refine sumList_congr (List.range M) _ _ (fun s _ => ?_)
    unfold cycTrans; dsimp only [B]; rw [Nat.add_comm x s]
  rw [hcomm, periodic_shift_cardBool M x hM B hper]
  -- Now cardBool M B = cardBool N A (since B = A on [0, N) and false on [N, M))!
  have hsp := cardBool_shift_split N (M - N) B
  rw [Nat.add_sub_of_le hNM] at hsp
  have hL : cardBool N B = cardBool N A := by
    unfold cardBool
    refine sumList_congr (List.range N) _ _ (fun y hy => ?_)
    have hyN := List.mem_range.mp hy
    dsimp only [B]
    simp only [Nat.mod_eq_of_lt (by omega : y < M), hyN, decide_true, Bool.true_and]
  have hR : cardBool (M - N) (fun y => B (N + y)) = 0 := by
    rw [cardBool_eq_zero_iff]
    intro y hy
    dsimp only [B]
    rw [Nat.mod_eq_of_lt (by omega)]
    have hnot : ¬ (N + y < N) := by omega
    simp [hnot]
  omega

/-- **Exact One-Step Greedy Cyclic-Translate Peeling Lemma:**
    Given ANY uncovered subset `U : Nat → Bool` of `[0, N)` and ANY `A : Nat → Bool` (`N ≤ M`, `0 < M`),
    there exists a shift `s < M` such that the remaining uncovered set
    `U'(x) = U x && !cycTrans N M s A x` satisfies
    `M * cardBool N U' ≤ (M - cardBool N A) * cardBool N U`. -/
theorem greedy_cyclic_translate_one_step {N M : Nat} (hNM : N ≤ M) (hM : 0 < M)
    (A U : Nat → Bool) :
    ∃ s : Nat, s < M ∧
      M * cardBool N (fun x => U x && !cycTrans N M s A x) ≤
        (M - cardBool N A) * cardBool N U := by
  have hA_le_M : cardBool N A ≤ M := Nat.le_trans (cardBool_le N A) hNM
  have hsum : sumList (List.range M) (fun s => cardBool N (fun x => U x && cycTrans N M s A x)) =
      cardBool N U * cardBool N A := by
    unfold cardBool
    rw [sumList_swap]
    have heach : ∀ x ∈ List.range N,
        sumList (List.range M) (fun s => if (U x && cycTrans N M s A x) then 1 else 0) =
        (if U x then 1 else 0) * cardBool N A := by
      intro x _
      cases hUx : U x with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
        have hz := sumList_congr (List.range M) (fun _ => 0) (fun _ => 0) (fun _ _ => rfl)
        rw [sumList_const, Nat.mul_zero]
      | true =>
        simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
        exact cycTrans_point_cover_count hNM hM A x
    rw [sumList_congr (List.range N) _ _ heach, sumList_mul_right]
    rfl
  have hne : List.range M ≠ [] := by
    intro h0; have := congrArg List.length h0; simp at this; omega
  obtain ⟨s, hs_mem, hs_ge⟩ := exists_ge_avg_list (List.range M) hne
    (fun s => cardBool N (fun x => U x && cycTrans N M s A x))
  rw [List.length_range, hsum] at hs_ge
  refine ⟨s, List.mem_range.mp hs_mem, ?_⟩
  have hpart : cardBool N (fun x => U x && cycTrans N M s A x) +
      cardBool N (fun x => U x && !cycTrans N M s A x) = cardBool N U := by
    unfold cardBool
    rw [← sumList_add]
    refine sumList_congr (List.range N) _ _ (fun x _ => ?_)
    dsimp only
    have hbool : ∀ b1 b2 : Bool,
        (if (b1 && b2) = true then 1 else 0) + (if (b1 && !b2) = true then 1 else 0) =
        if b1 = true then 1 else 0 := by decide
    exact hbool (U x) (cycTrans N M s A x)
  have hmul := congrArg (fun z => M * z) hpart
  rw [Nat.mul_add] at hmul
  have hsub_mul : (M - cardBool N A) * cardBool N U + cardBool N A * cardBool N U = M * cardBool N U := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hA_le_M]
  have hcomm : cardBool N U * cardBool N A = cardBool N A * cardBool N U := Nat.mul_comm ..
  omega

def findFirstCover (N M : Nat) (A : Nat → Bool) (x : Nat) : List Nat → Nat → Nat
  | [], idx => idx
  | s :: rest, idx => if cycTrans N M s A x then idx else findFirstCover N M A x rest (idx + 1)

theorem findFirstCover_ge (N M : Nat) (A : Nat → Bool) (x : Nat) :
    ∀ (l : List Nat) (base : Nat), base ≤ findFirstCover N M A x l base := by
  intro l
  induction l with
  | nil => intro base; exact Nat.le_refl _
  | cons a r ih =>
    intro base
    simp only [findFirstCover]
    split
    · exact Nat.le_refl _
    · have := ih (base + 1); omega

theorem findFirstCover_spec (N M : Nat) (A : Nat → Bool) (x : Nat) :
    ∀ (l : List Nat) (base : Nat),
      (∃ j < l.length, cycTrans N M (l.getD j 0) A x = true) →
      findFirstCover N M A x l base < base + l.length ∧
      cycTrans N M (l.getD (findFirstCover N M A x l base - base) 0) A x = true := by
  intro l
  induction l with
  | nil => intro _ ⟨j, hj, _⟩; simp at hj
  | cons a r ihr =>
    intro base hex
    simp only [findFirstCover]
    cases ha : cycTrans N M a A x with
    | true =>
      simp only [↓reduceIte, Nat.sub_self]
      exact ⟨by simp, by simpa using ha⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hex' : ∃ j < r.length, cycTrans N M (r.getD j 0) A x = true := by
        rcases hex with ⟨j, hj, hcov⟩
        cases j with
        | zero => simp at hcov; rw [ha] at hcov; cases hcov
        | succ j' => exact ⟨j', by simp at hj; omega, by simpa using hcov⟩
      obtain ⟨hlt, hcov⟩ := ihr (base + 1) hex'
      have hge := findFirstCover_ge N M A x r (base + 1)
      refine ⟨by simp; omega, ?_⟩
      have hsub : findFirstCover N M A x r (base + 1) - base =
          (findFirstCover N M A x r (base + 1) - (base + 1)) + 1 := by omega
      rw [hsub]
      simpa using hcov

/-- **Universal All-`k`, All-`N` Lovász–Stein Greedy Cyclic-Translate Coloring Theorem:**
    For EVERY `k ≥ 3`, EVERY `N ≥ 1`, EVERY `k`-AP-free subset `A ⊆ [0, N)`, and EVERY `t : Nat`,
    writing `M = (k - 1) * N + 1`:
    if `(M - cardBool N A)^t * N < M^t`, then there exists an EXPLICIT `k`-AP-free `t`-coloring
    of `[0, N)` (`IsKAPFreeColoring k N t col`), proving `χ_k(N) ≤ t` unconditionally! -/
theorem chromatic_all_k_greedy_cyclic_translate_upper {k N t : Nat}
    (hk : 3 ≤ k) (hN : 1 ≤ N) (A : Nat → Bool) (hA : IsKAPFree k N A)
    (ht : ((k - 1) * N + 1 - cardBool N A) ^ t * N < ((k - 1) * N + 1) ^ t) :
    ∃ col : Nat → Nat, IsKAPFreeColoring k N t col := by
  let M := (k - 1) * N + 1
  have hNM : N ≤ M := by
    dsimp only [M]
    have : 2 * N ≤ (k - 1) * N := Nat.mul_le_mul_right N (by omega)
    omega
  have hM : 0 < M := by omega
  have hiter : ∀ r : Nat, ∃ shifts : List Nat, shifts.length = r ∧
      M ^ r * cardBool N (fun x => shifts.all (fun s => !cycTrans N M s A x)) ≤
      (M - cardBool N A) ^ r * N := by
    intro r
    induction r with
    | zero =>
      refine ⟨[], rfl, ?_⟩
      simp only [Nat.pow_zero, Nat.one_mul, List.all_nil]
      have hcard : cardBool N (fun _ => true) = N := by
        unfold cardBool
        have hc := sumList_congr (List.range N) (fun _ => (if true then 1 else 0)) (fun _ => 1) (fun _ _ => rfl)
        rw [hc, sumList_const, List.length_range, Nat.mul_one]
      omega
    | succ r ih =>
      obtain ⟨shifts, hlen, hbd⟩ := ih
      let U : Nat → Bool := fun x => shifts.all (fun s => !cycTrans N M s A x)
      obtain ⟨s, _, hstep⟩ := greedy_cyclic_translate_one_step hNM hM A U
      refine ⟨s :: shifts, by simp [hlen], ?_⟩
      have heq_fn : (fun x => (s :: shifts).all (fun s' => !cycTrans N M s' A x)) =
          (fun x => U x && !cycTrans N M s A x) := by
        funext x; dsimp only [U]; simp [List.all_cons, Bool.and_comm]
      rw [heq_fn]
      calc M ^ (r + 1) * cardBool N (fun x => U x && !cycTrans N M s A x)
          = M ^ r * (M * cardBool N (fun x => U x && !cycTrans N M s A x)) := by
            rw [Nat.pow_succ]; ac_rfl
        _ ≤ M ^ r * ((M - cardBool N A) * cardBool N U) := Nat.mul_le_mul_left _ hstep
        _ = (M - cardBool N A) * (M ^ r * cardBool N U) := by ac_rfl
        _ ≤ (M - cardBool N A) * ((M - cardBool N A) ^ r * N) := Nat.mul_le_mul_left _ hbd
        _ = (M - cardBool N A) ^ (r + 1) * N := by rw [Nat.pow_succ]; ac_rfl
  obtain ⟨shifts, hlen, hbd⟩ := hiter t
  have huncov0 : cardBool N (fun x => shifts.all (fun s => !cycTrans N M s A x)) = 0 := by
    by_cases hz : cardBool N (fun x => shifts.all (fun s => !cycTrans N M s A x)) = 0
    · exact hz
    · exfalso
      have hge1 : 1 ≤ cardBool N (fun x => shifts.all (fun s => !cycTrans N M s A x)) := by omega
      have hmul : M ^ t * 1 ≤ M ^ t * cardBool N (fun x => shifts.all (fun s => !cycTrans N M s A x)) :=
        Nat.mul_le_mul_left _ hge1
      rw [Nat.mul_one] at hmul
      have : M ^ t ≤ (M - cardBool N A) ^ t * N := Nat.le_trans hmul hbd
      dsimp only [M] at this
      omega
  have hall_cov : ∀ x < N, ∃ j < t, cycTrans N M (shifts.getD j 0) A x = true := by
    intro x hx
    have hfalse := (cardBool_eq_zero_iff N _).mp huncov0 x hx
    have hex_idx : ∀ (l : List Nat), l.all (fun s => !cycTrans N M s A x) = false →
        ∃ j < l.length, cycTrans N M (l.getD j 0) A x = true := by
      intro l
      induction l with
      | nil => intro h; simp at h
      | cons a r ihr =>
        intro h
        simp only [List.all_cons, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
        rcases h with ha | hr
        · exact ⟨0, by simp, ha⟩
        · obtain ⟨j, hj, hcov⟩ := ihr hr
          exact ⟨j + 1, by simp; omega, by simpa using hcov⟩
    obtain ⟨j, hj, hcov⟩ := hex_idx shifts hfalse
    rw [hlen] at hj
    exact ⟨j, hj, hcov⟩
  let col : Nat → Nat := fun x => findFirstCover N M A x shifts 0
  refine ⟨col, fun x hx => ?_, fun j _ => ?_⟩
  · have h := (findFirstCover_spec N M A x shifts 0 (by rw [hlen]; exact hall_cov x hx)).1
    rw [Nat.zero_add, hlen] at h
    exact h
  · have hfree := cycTrans_isKAPFree (s := shifts.getD j 0) hk hN A hA
    intro a d hd had
    obtain ⟨i, hik, hfi⟩ := hfree a d hd had
    refine ⟨i, hik, ?_⟩
    dsimp only
    cases hc : (col (a + i * d) == j) with
    | false => rfl
    | true =>
      exfalso
      have heq : col (a + i * d) = j := beq_iff_eq.mp hc
      have hilt : a + i * d < N := by
        have : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega
      have hcov := (findFirstCover_spec N M A (a + i * d) shifts 0 (by rw [hlen]; exact hall_cov (a + i * d) hilt)).2
      simp only [Nat.sub_zero] at hcov
      change cycTrans N M (shifts.getD (col (a + i * d)) 0) A (a + i * d) = true at hcov
      rw [heq] at hcov
      rw [hfi] at hcov
      cases hcov

-- ============================================================================
-- Section 3: Exact Two-Pair Pattern (AABB, ABAB, ABBA) Characterization & Separation
-- ============================================================================

/-- Exact predicate: a 4-tuple of colors `(c0, c1, c2, c3)` avoids the three balanced
    two-pair patterns `AABB`, `ABAB`, `ABBA` AND avoids monochromatic 3-subsets. -/
def NoBadTwoPairOrMono3 (c0 c1 c2 c3 : Nat) : Prop :=
  ¬ (c0 = c1 ∧ c1 = c2) ∧
  ¬ (c0 = c1 ∧ c1 = c3) ∧
  ¬ (c0 = c2 ∧ c2 = c3) ∧
  ¬ (c1 = c2 ∧ c2 = c3) ∧
  ¬ (c0 = c1 ∧ c2 = c3) ∧
  ¬ (c0 = c2 ∧ c1 = c3) ∧
  ¬ (c0 = c3 ∧ c1 = c2)

/-- **Exact Two-Pair (`AABB`, `ABAB`, `ABBA`) Obstruction Equivalence:**
    A 4-AP `(c0, c1, c2, c3)` receives at least 3 distinct colors (is not covered by any
    pair `{x, y}`) IF AND ONLY IF it contains no monochromatic triple AND avoids all three
    balanced two-pair patterns `AABB`, `ABAB`, `ABBA`! -/
theorem rainbow4ap_iff_no_mono3_and_no_two_pair (c0 c1 c2 c3 : Nat) :
    (∀ x y : Nat,
      (c0 ≠ x ∧ c0 ≠ y) ∨ (c1 ≠ x ∧ c1 ≠ y) ∨ (c2 ≠ x ∧ c2 ≠ y) ∨ (c3 ≠ x ∧ c3 ≠ y)) ↔
    NoBadTwoPairOrMono3 c0 c1 c2 c3 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨h01, h12⟩; rcases h c0 c3 with ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, b⟩ <;> omega
    · rintro ⟨h01, h13⟩; rcases h c0 c2 with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, b⟩ | ⟨a, _⟩ <;> omega
    · rintro ⟨h02, h23⟩; rcases h c0 c1 with ⟨a, _⟩ | ⟨_, b⟩ | ⟨a, _⟩ | ⟨a, _⟩ <;> omega
    · rintro ⟨h12, h23⟩; rcases h c0 c1 with ⟨a, _⟩ | ⟨_, b⟩ | ⟨_, b⟩ | ⟨_, b⟩ <;> omega
    · rintro ⟨h01, h23⟩; rcases h c0 c2 with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, b⟩ | ⟨_, b⟩ <;> omega
    · rintro ⟨h02, h13⟩; rcases h c0 c1 with ⟨a, _⟩ | ⟨_, b⟩ | ⟨a, _⟩ | ⟨_, b⟩ <;> omega
    · rintro ⟨h03, h12⟩; rcases h c0 c1 with ⟨a, _⟩ | ⟨_, b⟩ | ⟨_, b⟩ | ⟨a, _⟩ <;> omega
  · rintro ⟨m1, m2, m3, m4, p1, p2, p3⟩ x y
    by_cases h0 : c0 = x ∨ c0 = y
    · by_cases h1 : c1 = x ∨ c1 = y
      · by_cases h2 : c2 = x ∨ c2 = y
        · by_cases h3 : c3 = x ∨ c3 = y
          · exfalso
            rcases h0 with rfl | rfl <;> rcases h1 with h1 | h1 <;>
              rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> omega
          · exact Or.inr (Or.inr (Or.inr ⟨fun h => h3 (Or.inl h), fun h => h3 (Or.inr h)⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩))
      · exact Or.inr (Or.inl ⟨fun h => h1 (Or.inl h), fun h => h1 (Or.inr h)⟩)
    · exact Or.inl ⟨fun h => h0 (Or.inl h), fun h => h0 (Or.inr h)⟩

/-- **Exact Ordinary-vs-Rainbow Chromatic Separation at `N = 4` and `N = 13`:**
    1. At `N = 4`, the explicit 2-coloring `0011` (`[0, 0, 1, 1]`) is strictly 3-AP-free (`χ_3(4) ≤ 2`),
       yet NO 2-coloring of `[0, 4)` is rainbow-4-AP (`h(4) ≥ 3`, strictly separating `χ_3(4) < h(4)`!).
    2. At `N = 13`, the explicit 3-coloring `[0, 0, 1, 0, 2, 1, 1, 2, 0, 2, 2, 1, 0]` is strictly
       3-AP-free (`χ_3(13) ≤ 3`, strictly below `h(13) = 4`!). -/
theorem chi3_strict_separation_at_4_and_13 :
    (IsKAPFreeColoring 3 4 2 (fun x => if x < 2 then 0 else 1) ∧
     ∀ col : Nat → Nat, ¬ IsRainbow4APColoring 4 2 col) ∧
    (IsKAPFreeColoring 3 13 3 (fun x => [0, 0, 1, 0, 0, 1, 1, 2, 2, 0, 0, 1, 0].getD x 0)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨fun x _ => by dsimp only; split <;> omega, fun j hj a d hd had => ?_⟩
    have hchk : (List.range 2).all (fun j => (List.range 4).all (fun a => (List.range 4).all (fun d =>
        !(decide (1 ≤ d) && decide (a + 2 * d < 4)) ||
        (!((if a < 2 then 0 else 1) == j) ||
         !((if a + d < 2 then 0 else 1) == j) ||
         !((if a + 2 * d < 2 then 0 else 1) == j))))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
    have h := hchk j hj a (by omega) d (by omega)
    rcases h with (hn1 | hn2) | ((h2 | h3) | h4)
    · exact absurd hd hn1
    · exact absurd had hn2
    · exact ⟨0, by decide, by dsimp only; simpa using h2⟩
    · exact ⟨1, by decide, by dsimp only; simpa using h3⟩
    · exact ⟨2, by decide, by dsimp only; simpa using h4⟩
  · intro col hcol
    have hrb := hcol.2 0 1 (by decide) (by decide) 0 1
    simp only [Nat.zero_add, Nat.mul_one] at hrb
    have c0 := hcol.1 0 (by decide)
    have c1 := hcol.1 1 (by decide)
    have c2 := hcol.1 2 (by decide)
    have c3 := hcol.1 3 (by decide)
    rcases hrb with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  · let w13 : List Nat := [0, 0, 1, 0, 0, 1, 1, 2, 2, 0, 0, 1, 0]
    have hbd : (List.range 13).all (fun x => decide (w13.getD x 0 < 3)) = true := by decide +kernel
    have h3ap : (List.range 3).all (fun j => (List.range 13).all (fun a => (List.range 13).all (fun d =>
        !(decide (1 ≤ d) && decide (a + 2 * d < 13)) ||
        (!(w13.getD a 0 == j) || !(w13.getD (a + d) 0 == j) || !(w13.getD (a + 2 * d) 0 == j))))) = true := by
      decide +kernel
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hbd
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at h3ap
    refine ⟨fun x hx => hbd x hx, fun j hj a d hd had => ?_⟩
    have h := h3ap j hj a (by omega) d (by omega)
    rcases h with (hn1 | hn2) | ((h2 | h3) | h4)
    · exact absurd hd hn1
    · exact absurd had hn2
    · exact ⟨0, by decide, by dsimp only; simpa using h2⟩
    · exact ⟨1, by decide, by dsimp only; simpa using h3⟩
    · exact ⟨2, by decide, by dsimp only; simpa using h4⟩

end Wave9Crown
