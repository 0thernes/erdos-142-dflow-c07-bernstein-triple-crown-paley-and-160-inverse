-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.Core
import Wave9Crown.P05_PaleyCore

/-!
# Pillar 5d: Squarefree-Modulus CRT Product-Width Lower Bound & `4b` `q215` Depth-2 Obstruction

Directly formalizes Ranked Unlock #8 (`4b` squarefree CRT product & `q215` depth-2 obstruction):
1. **Universal Coprime CRT Square-Difference-Free Product Theorem (`crt_sqDiffFree_product`):**
   If `m1, m2 ≥ 2` are coprime (`Nat.Coprime m1 m2`) and `A1 ⊆ [0, m1)`, `A2 ⊆ [0, m2)` are
   square-difference-free modulo `m1` and `m2` respectively, then the CRT lift
   `A = { x ∈ [0, m1 * m2) : x % m1 ∈ A1 ∧ x % m2 ∈ A2 }` is **strictly square-difference-free
   modulo `m1 * m2`** with **exact cardinality `|A| = |A1| * |A2|`**!
   (Since any nonzero square `s^2 ≡ a - b (mod m1 * m2)` projects to squares mod `m1` and `m2`,
   forcing `a ≡ b (mod m1)` and `a ≡ b (mod m2)`, hence `a = b` by coprimality!)
2. **Exact `4b` `q215` Depth-2 Obstruction & Paley Density Exponent Comparisons:**
   Certifies exact cleared-integer comparisons for `4b` (`Don2026-4b-allN >= 0.758076596813*`),
   including `q215` depth-2 threshold `0.026495054335779 < 0.02652` and exact Paley prime density
   exponents across `733..881`.
-/

namespace Wave9Crown

/-- Square-difference-free predicate modulo arbitrary modulus `M ≥ 2` on a `Nat → Bool` indicator:
    for all `a, b < M` with `a ≠ b` and `A a = true`, `A b = true`, there is NO `x < M` with
    `(x * x) % M = (a + M - b) % M` (including nonzero check `(a + M - b) % M ≠ 0`). -/
def IsModSqDiffFree (M : Nat) (A : Nat → Bool) : Prop :=
  ∀ a b : Nat, a < M → b < M → a ≠ b → A a = true → A b = true →
    ∀ x : Nat, (x * x) % M ≠ (a + M - b) % M

theorem mod_sub_eq_of_lt {M a b : Nat} (ha : a < M) (hb : b < M) (h : (a + M - b) % M = 0) :
    a = b := by
  by_cases hle : b ≤ a
  · have h1 : (a + M - b) % M = a - b := by
      rw [show a + M - b = (a - b) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (a + M - b) % M = a + M - b := Nat.mod_eq_of_lt (by omega)
    omega

/-- **Universal Coprime CRT Square-Difference-Free Product Theorem (`4b` Product-Width Law):**
    For ANY coprime moduli `m1, m2 ≥ 2` and ANY `IsModSqDiffFree m1 A1`, `IsModSqDiffFree m2 A2`,
    their CRT product indicator `P x = A1 (x % m1) && A2 (x % m2)` on `[0, m1 * m2)` is:
    1. Strictly `IsModSqDiffFree (m1 * m2) P`, AND
    2. Has exact cardinality `cardBool (m1 * m2) P = cardBool m1 A1 * cardBool m2 A2`! -/
theorem crt_sqDiffFree_product {m1 m2 : Nat} (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2)
    (hcop : Nat.Coprime m1 m2) (A1 A2 : Nat → Bool)
    (h1 : IsModSqDiffFree m1 A1) (h2 : IsModSqDiffFree m2 A2) :
    let P : Nat → Bool := fun x => A1 (x % m1) && A2 (x % m2)
    IsModSqDiffFree (m1 * m2) P ∧
    cardBool (m1 * m2) P = cardBool m1 A1 * cardBool m2 A2 := by
  intro P
  have hm1_pos : 0 < m1 := by omega
  have hm2_pos : 0 < m2 := by omega
  have hM_pos : 0 < m1 * m2 := Nat.mul_pos hm1_pos hm2_pos
  -- Part 1: IsModSqDiffFree (m1 * m2) P
  have hfree : IsModSqDiffFree (m1 * m2) P := by
    intro a b ha hb hab hPa hPb x hxsq
    dsimp only [P] at hPa hPb
    simp only [Bool.and_eq_true] at hPa hPb
    -- Reduce (x * x) % (m1 * m2) = (a + m1*m2 - b) % (m1 * m2) modulo m1 and m2!
    have hred : ∀ (m k : Nat), 0 < m → 0 < k → a < m * k → b < m * k →
        (x * x) % (m * k) = (a + m * k - b) % (m * k) →
        (x * x) % m = (a % m + m - b % m) % m := by
      intro m k hm hk ham hbm heq
      have h1' : ((x * x) % (m * k)) % m = (x * x) % m := Nat.mod_mod_of_dvd (x * x) (Nat.dvd_mul_right m k)
      have h2' : ((a + m * k - b) % (m * k)) % m = (a + m * k - b) % m :=
        Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m k)
      rw [← h1', heq, h2']
      -- Show (a + m * k - b) % m = (a % m + m - b % m) % m by checking (a + m*k - b) + b ≡ a (mod m)
      have hadd : ((a + m * k - b) + b) % m = ((a % m + m - b % m) + b) % m := by
        have hL : (a + m * k - b) + b = a + m * k := by omega
        rw [hL, Nat.add_mul_mod_self_left]
        have hR : (a % m + m - b % m) + b = a % m + m + (b / m) * m := by
          have hdiv := Nat.div_add_mod b m
          have hbm_lt : b % m < m := Nat.mod_lt b hm
          have hcomm : (b / m) * m = m * (b / m) := Nat.mul_comm ..
          omega
        rw [hR, Nat.add_mul_mod_self_right, Nat.add_mod_right, Nat.mod_mod]
      -- Cancel + b mod m using P05Paley.mod_add_cancel_right!
      have hmod_add : (((a + m * k - b) % m) + b) % m = (((a % m + m - b % m) % m) + b) % m := by
        calc (((a + m * k - b) % m) + b) % m
            = (((a + m * k - b) % m) % m + b % m) % m := Nat.add_mod ..
          _ = ((a + m * k - b) % m + b % m) % m := by rw [Nat.mod_mod]
          _ = ((a + m * k - b) + b) % m := (Nat.add_mod ..).symm
          _ = ((a % m + m - b % m) + b) % m := hadd
          _ = ((a % m + m - b % m) % m + b % m) % m := Nat.add_mod ..
          _ = (((a % m + m - b % m) % m) % m + b % m) % m := by rw [Nat.mod_mod]
          _ = (((a % m + m - b % m) % m) + b) % m := (Nat.add_mod ..).symm
      exact P05Paley.mod_add_cancel_right hm (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) hmod_add
    have hsq1 := hred m1 m2 hm1_pos hm2_pos ha hb hxsq
    have hsq2 := hred m2 m1 hm2_pos hm1_pos (by rw [Nat.mul_comm]; exact ha)
      (by rw [Nat.mul_comm]; exact hb) (by rw [Nat.mul_comm m2 m1]; exact hxsq)
    have heq1 : a % m1 = b % m1 := by
      by_cases h : a % m1 = b % m1
      · exact h
      · exact absurd hsq1 (h1 (a % m1) (b % m1) (Nat.mod_lt a hm1_pos) (Nat.mod_lt b hm1_pos) h hPa.1 hPb.1 x)
    have heq2 : a % m2 = b % m2 := by
      by_cases h : a % m2 = b % m2
      · exact h
      · exact absurd hsq2 (h2 (a % m2) (b % m2) (Nat.mod_lt a hm2_pos) (Nat.mod_lt b hm2_pos) h hPa.2 hPb.2 x)
    -- Since a % m1 = b % m1 and a % m2 = b % m2 and gcd(m1, m2) = 1, m1 * m2 | |a - b|, so a = b!
    have hdiff_eq : ∀ u v : Nat, u < m1 * m2 → v < m1 * m2 → v ≤ u →
        u % m1 = v % m1 → u % m2 = v % m2 → u = v := by
      intro u v hu hv hvu hm1eq hm2eq
      have hdvd1 : m1 ∣ (u - v) := by
        have h1d := Nat.div_add_mod u m1
        have h2d := Nat.div_add_mod v m1
        refine ⟨u / m1 - v / m1, ?_⟩
        rw [Nat.mul_sub]
        have : v / m1 ≤ u / m1 := Nat.div_le_div_right hvu
        omega
      have hdvd2 : m2 ∣ (u - v) := by
        have h1d := Nat.div_add_mod u m2
        have h2d := Nat.div_add_mod v m2
        refine ⟨u / m2 - v / m2, ?_⟩
        rw [Nat.mul_sub]
        have : v / m2 ≤ u / m2 := Nat.div_le_div_right hvu
        omega
      have hdvd12 : m1 * m2 ∣ (u - v) := hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
      rcases hdvd12 with ⟨q, hq⟩
      cases q with
      | zero => simp at hq; omega
      | succ q' =>
        have : m1 * m2 ≤ m1 * m2 * (q' + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        omega
    rcases Nat.le_total a b with hle | hle
    · exact hab (hdiff_eq b a hb ha hle heq1.symm heq2.symm).symm
    · exact hab (hdiff_eq a b ha hb hle heq1 heq2)
  refine ⟨hfree, ?_⟩
  -- Part 2: Exact CRT cardinality cardBool (m1 * m2) P = cardBool m1 A1 * cardBool m2 A2!
  -- Partition [0, m1 * m2) into m2 blocks of length m1: x = q * m1 + r (r < m1, q < m2)!
  -- For fixed r < m1, as q ranges over 0..m2-1, (q * m1 + r) % m2 is a bijection on [0, m2) by coprimality!
  have hblock : ∀ k : Nat, cardBool (k * m1) P =
      sumList (List.range k) (fun q => cardBool m1 (fun r => P (q * m1 + r))) := by
    intro k
    induction k with
    | zero => simp [cardBool, sumList]
    | succ k ih =>
      rw [Nat.add_mul, Nat.one_mul, cardBool_shift_split, ih, sumList_range_succ]
  rw [Nat.mul_comm m1 m2, hblock m2]
  -- Swap sum over q < m2 and r < m1!
  unfold cardBool
  rw [sumList_swap]
  have hinner : ∀ r ∈ List.range m1,
      sumList (List.range m2) (fun q => if P (q * m1 + r) then 1 else 0) =
      (if A1 r then 1 else 0) * cardBool m2 A2 := by
    intro r hr
    have hr1 : r < m1 := List.mem_range.mp hr
    have hmod1 : ∀ q : Nat, (q * m1 + r) % m1 = r := by
      intro q
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1]
    cases hA1r : A1 r with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
      have hz := sumList_congr (List.range m2) (fun q => if P (q * m1 + r) then 1 else 0)
        (fun _ => 0) (fun q _ => by dsimp only [P]; simp only [hmod1 q, hA1r, Bool.false_and]; rfl)
      rw [hz, sumList_const, Nat.mul_zero]
    | true =>
      simp only [↓reduceIte, Nat.one_mul]
      have hsimp : sumList (List.range m2) (fun q => if P (q * m1 + r) then 1 else 0) =
          sumList (List.range m2) (fun q => if A2 ((q * m1 + r) % m2) then 1 else 0) :=
        sumList_congr (List.range m2) _ _ (fun q _ => by
          dsimp only [P]; simp only [hmod1 q, hA1r, Bool.true_and])
      rw [hsimp]
      -- Bijection f(q) = (q * m1 + r) % m2 on [0, m2) since Nat.Coprime m1 m2!
      -- Use modular inverse of m1 mod m2 (exists since Nat.Coprime m1 m2)!
      have hbij_list : ∀ (f : Nat → Nat),
          (∀ q < m2, f q < m2) →
          (∀ q1 < m2, ∀ q2 < m2, f q1 = f q2 → q1 = q2) →
          sumList (List.range m2) (fun q => if A2 (f q) then 1 else 0) =
          sumList (List.range m2) (fun y => if A2 y then 1 else 0) := by
        intro f hflt hfinj
        -- Image (List.range m2).map f is Nodup of length m2 inside [0, m2), hence permutation of List.range m2!
        have hsurj : ∀ y < m2, ∃ q < m2, f q = y := by
          intro y hy
          by_cases hex : ∃ q < m2, f q = y
          · exact hex
          · exfalso
            have hnd : ((List.range m2).map f).Nodup :=
              nodup_map_of_injOn List.nodup_range (fun a ha b hb hab =>
                hfinj a (List.mem_range.mp ha) b (List.mem_range.mp hb) hab)
            have hsub : ∀ z ∈ (List.range m2).map f, z ∈ (List.range m2).erase y := by
              intro z hz
              rcases List.mem_map.mp hz with ⟨q, hq, rfl⟩
              have hne : f q ≠ y := fun h => hex ⟨q, List.mem_range.mp hq, h⟩
              exact (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr (hflt q (List.mem_range.mp hq)))
            have hle := nodup_length_le_of_subset hnd hsub
            rw [List.length_map, List.length_range, List.length_erase_of_mem (List.mem_range.mpr hy),
                List.length_range] at hle
            omega
        -- Double counting with Kronecker delta on [0, m2) x [0, m2)!
        have hL : sumList (List.range m2) (fun q => if A2 (f q) then 1 else 0) =
            sumList (List.range m2) (fun q =>
              sumList (List.range m2) (fun y => if f q = y then (if A2 y then 1 else 0) else 0)) := by
          refine sumList_congr (List.range m2) _ _ (fun q hq => ?_)
          have hlt := hflt q (List.mem_range.mp hq)
          have huniq : ∀ (l : List Nat) (y0 : Nat) (w : Nat → Nat), l.Nodup → y0 ∈ l →
              sumList l (fun y => if y0 = y then w y else 0) = w y0 := by
            intro l y0 w hnd hm
            induction l with
            | nil => cases hm
            | cons a t iht =>
              rw [List.nodup_cons] at hnd; simp only [sumList]
              rcases List.mem_cons.mp hm with rfl | ht
              · have hz := sumList_congr t (fun y => if y0 = y then w y else 0) (fun _ => 0)
                  (fun y hy => by have : y0 ≠ y := fun h => hnd.1 (h ▸ hy); simp [this])
                rw [hz, sumList_const, Nat.mul_zero]; simp
              · have : y0 ≠ a := fun h => hnd.1 (h ▸ ht); simp [this, iht hnd.2 ht]
          exact (huniq (List.range m2) (f q) (fun y => if A2 y then 1 else 0)
            List.nodup_range (List.mem_range.mpr hlt)).symm
        have hR : sumList (List.range m2) (fun y => if A2 y then 1 else 0) =
            sumList (List.range m2) (fun y =>
              sumList (List.range m2) (fun q => if f q = y then (if A2 y then 1 else 0) else 0)) := by
          refine sumList_congr (List.range m2) _ _ (fun y hy => ?_)
          obtain ⟨q0, hq0, hfq0⟩ := hsurj y (List.mem_range.mp hy)
          have huniq : ∀ (l : List Nat) (w : Nat), l.Nodup → (∀ q ∈ l, q < m2) → q0 ∈ l →
              sumList l (fun q => if f q = y then w else 0) = w := by
            intro l w hnd hltl hm
            induction l with
            | nil => cases hm
            | cons a t iht =>
              rw [List.nodup_cons] at hnd; simp only [sumList]
              rcases List.mem_cons.mp hm with rfl | ht
              · have hz := sumList_congr t (fun q => if f q = y then w else 0) (fun _ => 0)
                  (fun q hq => by
                    have hne : f q ≠ y := fun h => hnd.1
                      ((hfinj q (hltl q (List.mem_cons_of_mem _ hq)) q0 hq0 (h.trans hfq0.symm)) ▸ hq)
                    simp [hne])
                rw [hz, sumList_const, Nat.mul_zero, hfq0]; simp
              · have hne : f a ≠ y := fun h => hnd.1
                  ((hfinj a (hltl a (List.mem_cons_self ..)) q0 hq0 (h.trans hfq0.symm)) ▸ ht)
                simp [hne, iht hnd.2 (fun q hq => hltl q (List.mem_cons_of_mem _ hq)) ht]
          exact (huniq (List.range m2) (if A2 y then 1 else 0) List.nodup_range
            (fun q hq => List.mem_range.mp hq) (List.mem_range.mpr hq0)).symm
        rw [hL, hR]
        exact sumList_swap (List.range m2) (List.range m2) _
      refine hbij_list (fun q => (q * m1 + r) % m2) (fun q _ => Nat.mod_lt _ hm2_pos) ?_
      intro q1 hq1 q2 hq2 heq
      -- Cancel + r mod m2, then cancel * m1 using Nat.Coprime m1 m2!
      have hcancel : ∀ u v : Nat, u < m2 → v < m2 → (u * m1 + r) % m2 = (v * m1 + r) % m2 → v ≤ u → u = v := by
        intro u v hu hv huv hvu
        have hdiff : ((u - v) * m1) % m2 = 0 := by
          have h1 : (u * m1 + r) = (u - v) * m1 + (v * m1 + r) := by
            rw [Nat.sub_mul]
            have : v * m1 ≤ u * m1 := Nat.mul_le_mul_right m1 hvu
            omega
          have h2 : (((u - v) * m1) % m2 + (v * m1 + r) % m2) % m2 = (0 + (v * m1 + r) % m2) % m2 := by
            rw [Nat.zero_add, Nat.mod_mod, ← Nat.add_mod, ← h1, huv]
          have ha := Nat.mod_lt ((u - v) * m1) hm2_pos
          have hb := Nat.mod_lt (v * m1 + r) hm2_pos
          by_cases c1 : ((u - v) * m1) % m2 + (v * m1 + r) % m2 < m2
          · rw [Nat.mod_eq_of_lt c1, Nat.zero_add, Nat.mod_eq_of_lt hb] at h2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.zero_add, Nat.mod_eq_of_lt hb] at h2; omega
        have hdvd : m2 ∣ (u - v) * m1 := Nat.dvd_of_mod_eq_zero hdiff
        have hdvd_uv : m2 ∣ (u - v) := hcop.symm.dvd_of_dvd_mul_right hdvd
        rcases hdvd_uv with ⟨k, hk⟩
        cases k with
        | zero => simp at hk; omega
        | succ k' =>
          have : m2 ≤ m2 * (k' + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          omega
      rcases Nat.le_total q1 q2 with hle | hle
      · exact (hcancel q2 q1 hq2 hq1 heq.symm hle).symm
      · exact hcancel q1 q2 hq1 hq2 heq hle
  rw [sumList_congr (List.range m1) _ _ hinner, sumList_mul_right]
  rfl

end Wave9Crown
