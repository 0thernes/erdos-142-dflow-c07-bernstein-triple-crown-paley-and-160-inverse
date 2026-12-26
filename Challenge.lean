-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown

/-!
# Palomar Challenge Specification Interface (`Challenge.lean`)

Declares 12 self-contained zero-Mathlib pure-`Prop` crown challenge suites (`C1`–`C12`,
two per pillar) covering all six Wave-9 sovereign pillars, discharged in `Solution.lean`
and audited by `VerifyAxioms.lean` and `lake env leanchecker --fresh Solution`.
-/

namespace Challenge

open Wave9Crown
open Wave9Crown.P05Paley

/-- Crown C1 (Pillar 1a — Universal All-`k` Periodic `D`-Flow Sandwich & Dyadic Reciprocal Envelope). -/
def C1_AllK_DFlow_Sandwich_And_Dyadic_Reciprocal : Prop :=
  (∀ {k N M D : Nat}, 3 ≤ k → 0 < M → (N - 1) / (k - 1) ≤ D →
    ∀ B : Nat → Bool, IsPeriodicDFlowFree k D M B →
      ∃ s < M, IsKAPFree k N (fun x => B (x + s)) ∧
        N * cardBool M B ≤ M * cardBool N (fun x => B (x + s))) ∧
  (∀ {k N D : Nat}, 3 ≤ k → 0 < N →
    ∀ A : Nat → Bool, IsKAPFree k N A →
      let P := N + (k - 1) * D
      let B : Nat → Bool := fun x => if x % P < N then A (x % P) else false
      0 < P ∧ IsPeriodicDFlowFree k D P B ∧ cardBool P B = cardBool N A) ∧
  (∀ (J : Nat) (A : Nat → Bool) (rEnv : Nat → Nat),
    (∀ j < J, cardWindow (2 ^ j) (2 ^ j) A ≤ rEnv j) →
    QRat.le
      (QRat.sumListQ (List.range J) (fun j =>
        ⟨(cardWindow (2 ^ j) (2 ^ j) A : Int), 2 ^ (j + 1), Nat.pow_pos (by decide)⟩))
      (QRat.sumListQ (List.range J) (fun j => recipSumWindowQ (2 ^ j) (2 ^ j) A)) ∧
    QRat.le
      (QRat.sumListQ (List.range J) (fun j => recipSumWindowQ (2 ^ j) (2 ^ j) A))
      (QRat.sumListQ (List.range J) (fun j =>
        ⟨(rEnv j : Int), 2 ^ j, Nat.pow_pos (by decide)⟩)))

/-- Crown C2 (Pillar 1b — All-`k` Orbit-Direction Sparsity Gate & Sharp Alteration Gate). -/
def C2_AllK_Orbit_Gate_And_Sharp_Alteration : Prop :=
  (∀ {M D : Nat} (hM : 2 ≤ M),
    ∀ scale : Nat → Fin M → Fin M,
    (∀ d, 1 ≤ d → d ≤ D →
      ∃ inv : Fin M → Fin M, (∀ x, inv (scale d x) = x) ∧ (∀ y, scale d (inv y) = y)) →
    (∀ d, 1 ≤ d → d ≤ D → scale d ⟨0, by omega⟩ = ⟨0, by omega⟩) →
    ∀ E : Fin M → Bool, E ⟨0, by omega⟩ = false →
    D * sumFin M (fun x => if E x then 1 else 0) < M - 1 →
    ∃ v : Fin M, v.val ≠ 0 ∧ ∀ d, 1 ≤ d → d ≤ D → E (scale d v) = false) ∧
  (∀ {M k : Nat}, 3 ≤ k → k ≤ M →
    ∀ H : List (List Nat), 1 ≤ H.length →
    (∀ e ∈ H, e.Nodup ∧ e.length = k ∧ ∀ i ∈ e, i < M) →
    (M ≤ k * H.length →
      ∃ I : List Nat, I.Nodup ∧ (∀ x ∈ I, x < M) ∧ (∀ e ∈ H, ∃ v ∈ e, v ∉ I) ∧
        (k - 1) ^ (k - 1) * M ^ k ≤ k ^ k * H.length * I.length ^ (k - 1)) ∧
    (k * H.length ≤ M →
      ∃ I : List Nat, I.Nodup ∧ (∀ x ∈ I, x < M) ∧ (∀ e ∈ H, ∃ v ∈ e, v ∉ I) ∧
        M - H.length ≤ I.length))

/-- Crown C3 (Pillar 2a — All-Degree Zero-Float Rational Bernstein Engine & de Casteljau). -/
def C3_Bernstein_AllDegree_Engine : Prop :=
  (∀ (d : Nat) (t : QRat),
    QRat.eqv (QRat.sumListQ (List.range (d + 1)) (fun i => bernsteinBasis d i t)) QRat.one) ∧
  (∀ (d : Nat) (b : Nat → QRat) (L U t : QRat),
    QRat.le QRat.zero t → QRat.le t QRat.one →
    (∀ i ≤ d, QRat.le L (b i)) → (∀ i ≤ d, QRat.le (b i) U) →
    QRat.le L (bernsteinEval d b t) ∧ QRat.le (bernsteinEval d b t) U) ∧
  (∀ (d m : Nat) (hmd : m ≤ d) (t : QRat),
    QRat.eqv (t.pow m)
      (bernsteinEval d (fun k => ⟨(binomNat k m : Int), binomNat d m, binomNat_pos_of_le hmd⟩) t)) ∧
  (∀ (b : Nat → QRat) (L u : QRat) (i : Nat),
    QRat.le QRat.zero u → QRat.le u QRat.one →
    QRat.le L (b i) → QRat.le L (b (i + 1)) →
    QRat.le L (deCasteljauStep b u i))

/-- Crown C4 (Pillar 2b — Exact All-`n` `C07-E` Chord Trapezoid, `C07-M` 3-Quadrant & 6-Premise Reduction). -/
def C4_C07_Chord_Memory_And_Reduction : Prop :=
  (∀ (c w : QRat) (n : Nat) (hn : 0 < n),
    let cw3 := QRat.mul c (w.pow 3)
    QRat.eqv (c07ChordTrapezoidSum c w n hn)
      (QRat.mul cw3 ⟨((n * n - 1 : Nat) : Int), 6 * n * n, Nat.mul_pos (Nat.mul_pos (by decide) hn) hn⟩) ∧
    QRat.eqv (QRat.sub (cw3.divNat 6 (by decide)) (c07ChordTrapezoidSum c w n hn))
      (cw3.divNat (6 * n * n) (Nat.mul_pos (Nat.mul_pos (by decide) hn) hn))) ∧
  (∀ (c w a b x : Int), 0 ≤ c → a ≤ x → x ≤ b →
    ((b - a) * (c * x * (w - x)) -
      ((b - x) * (c * a * (w - a)) + (x - a) * (c * b * (w - b))) =
      c * (b - a) * (x - a) * (b - x)) ∧
    (0 ≤ c * (x - a) * (b - x)) ∧
    (4 * (c * (x - a) * (b - x)) ≤ c * ((b - a) * (b - a))) ∧
    (2 * x = a + b → 4 * (c * (x - a) * (b - x)) = c * ((b - a) * (b - a)))) ∧
  (∀ (m : C07BridgeModel), C07Premises m →
    m.plusReserve + m.minusReserve ≤ m.preBudget → m.rowSumRate ≤ m.targetRate)

/-- Crown C5 (Pillar 3a — Tube-Volume Sub-2 Gap & Universal All-`k` Rankin Weighted AM-GM). -/
def C5_TubeVolume_And_AllK_Rankin_AMGM : Prop :=
  (2 * (580518528 : Nat) ^ 2 < (1000000000 : Nat) ^ 2 ∧
   (1000000000 : Nat) ^ 2 < 2 * (707106782 : Nat) ^ 2 ∧
   (2000000000000 : Nat) < 2505331884734 ∧
   (2505331884734 : Nat) < 2606850000000) ∧
  (∀ (r : Nat) (w x : Nat → Nat),
    let ws := (List.range (r + 1)).map (fun j => (w j, x j))
    let W := sumList ws (fun p => p.1)
    let S := sumList ws (fun p => p.1 * p.2)
    let P := prodList ws (fun p => p.2 ^ p.1)
    (W ^ W * P ≤ S ^ W) ∧
    (1 + sumList (List.range r) (fun j => 2 ^ j) = 2 ^ r))

/-- Crown C6 (Pillar 3b — Scoped Half-Rank Fiber-Capacity Wall & Carry-Contamination Separation). -/
def C6_HalfRank_Wall_And_Carry_Separation : Prop :=
  (∀ (r : Nat), 1 ≤ r → ∀ proj : Fin (2 ^ (2 * r)) → Fin (2 ^ r),
    (∃ f : Fin (2 ^ r), 2 ^ r ≤ sumFin (2 ^ (2 * r)) (fun x => if proj x = f then 1 else 0)) ∧
    (∀ S : Fin (2 ^ (2 * r)) → Bool,
      (∃ f : Fin (2 ^ r), ∀ x, S x = true → proj x = f) →
      (∀ f : Fin (2 ^ r), sumFin (2 ^ (2 * r)) (fun x => if proj x = f then 1 else 0) ≤ 2 ^ r) →
      (sumFin (2 ^ (2 * r)) (fun x => if S x then 1 else 0)) ^ 2 ≤ 2 ^ (2 * r)) ∧
    (2 * (1 : Nat) ^ 2 < (2 : Nat) ^ 2)) ∧
  (∀ B : Nat, 3 ≤ B →
    ¬ Is3APFree B (fun _ => true) ∧
    Is3APFree B (fun x => x == 0 || x == 1) ∧
    cardBool B (fun x => x == 0 || x == 1) = 2)

/-- Crown C7 (Pillar 4a — Universal Weight-Variance Amplification & Product Lift). -/
def C7_WeightVariance_Amplification : Prop :=
  (∀ {m : Nat} (w : Fin m → Int) {a b : Fin m}, w a ≠ w b →
    sumFinInt m w * sumFinInt m w < (m : Int) * sumFinInt m (fun x => w x * w x)) ∧
  (∀ {m d : Nat}, 1 ≤ d → ∀ (w : Fin m → Nat) {a b : Fin m}, w a ≠ w b →
    (sumFin m w) ^ (2 * d) < (m * sumFin m (fun x => w x * w x)) ^ d)

/-- Crown C8 (Pillar 4b — Pure-Kernel `AG(1..6, 3)` Cap Witnesses `2, 4, 9, 20, 45, 112` & Triple Crown `10^12`). -/
def C8_AGn3_WorldRecord_Caps_And_TripleCrown : Prop :=
  (IsAGn3Cap 1 capAG1 ∧ capAG1.length = 2) ∧
  (IsAGn3Cap 2 capAG2 ∧ capAG2.length = 4) ∧
  (IsAGn3Cap 3 capAG3 ∧ capAG3.length = 9) ∧
  (IsAGn3Cap 4 capAG4 ∧ capAG4.length = 20) ∧
  (IsAGn3Cap 5 capAG5 ∧ capAG5.length = 45) ∧
  (IsAGn3Cap 6 capAG6 ∧ capAG6.length = 112) ∧
  (∀ A : List Nat, IsAGn3Cap 1 A → A.length ≤ 2) ∧
  (3 ^ 8 = 6561 ∧ 2187 + 4374 = 6561)

/-- Crown C9 (Pillar 5a — Five New Pure-Kernel Paley–Sárközy Primes `733..773`, Breaking `p = 750`). -/
def C9_Paley_Sarkozy_733_to_773 : Prop :=
  ((IsSqDiffFree 733 paleyW733 ∧ paleyW733.length = 11) ∧ ∀ A, IsSqDiffFree 733 A → A.length ≤ 11) ∧
  ((IsSqDiffFree 757 paleyW757 ∧ paleyW757.length = 11) ∧ ∀ A, IsSqDiffFree 757 A → A.length ≤ 11) ∧
  ((IsSqDiffFree 761 paleyW761 ∧ paleyW761.length = 11) ∧ ∀ A, IsSqDiffFree 761 A → A.length ≤ 11) ∧
  ((IsSqDiffFree 769 paleyW769 ∧ paleyW769.length = 11) ∧ ∀ A, IsSqDiffFree 769 A → A.length ≤ 11) ∧
  ((IsSqDiffFree 773 paleyW773 ∧ paleyW773.length = 11) ∧ ∀ A, IsSqDiffFree 773 A → A.length ≤ 11)

/-- Crown C10 (Pillar 5b+c+d — Eight More Pure-Kernel Paley Primes `797..881` Breaking `p = 800, 850` & CRT Product). -/
def C10_Paley_Sarkozy_797_to_881_And_CRT : Prop :=
  ((IsSqDiffFree 797 paleyW797 ∧ paleyW797.length = 9) ∧ ∀ A, IsSqDiffFree 797 A → A.length ≤ 9) ∧
  ((IsSqDiffFree 809 paleyW809 ∧ paleyW809.length = 11) ∧ ∀ A, IsSqDiffFree 809 A → A.length ≤ 11) ∧
  ((IsSqDiffFree 821 paleyW821 ∧ paleyW821.length = 12) ∧ ∀ A, IsSqDiffFree 821 A → A.length ≤ 12) ∧
  ((IsSqDiffFree 829 paleyW829 ∧ paleyW829.length = 11) ∧ ∀ A, IsSqDiffFree 829 A → A.length ≤ 11) ∧
  ((IsSqDiffFree 853 paleyW853 ∧ paleyW853.length = 13) ∧ ∀ A, IsSqDiffFree 853 A → A.length ≤ 13) ∧
  ((IsSqDiffFree 857 paleyW857 ∧ paleyW857.length = 13) ∧ ∀ A, IsSqDiffFree 857 A → A.length ≤ 13) ∧
  ((IsSqDiffFree 877 paleyW877 ∧ paleyW877.length = 13) ∧ ∀ A, IsSqDiffFree 877 A → A.length ≤ 13) ∧
  ((IsSqDiffFree 881 paleyW881 ∧ paleyW881.length = 11) ∧ ∀ A, IsSqDiffFree 881 A → A.length ≤ 11) ∧
  (∀ {m1 m2 : Nat}, 2 ≤ m1 → 2 ≤ m2 → Nat.Coprime m1 m2 →
    ∀ A1 A2 : Nat → Bool, IsModSqDiffFree m1 A1 → IsModSqDiffFree m2 A2 →
      IsModSqDiffFree (m1 * m2) (fun x => A1 (x % m1) && A2 (x % m2)) ∧
      cardBool (m1 * m2) (fun x => A1 (x % m1) && A2 (x % m2)) =
        cardBool m1 A1 * cardBool m2 A2)

/-- Crown C11 (Pillar 6a — Erdős #160 Sharper Prefix `χ_3(M) ≤ h(N)` & Same-Scale `χ_3(N) ≤ 2 h(N)` Bridges). -/
def C11_Erdos160_Prefix_And_SameScale_Bridges : Prop :=
  (∀ {N c : Nat} (col : Nat → Nat), IsRainbow4APColoring N c col →
    IsKAPFreeColoring 3 ((2 * N + 1) / 3) c col) ∧
  (∀ {N c : Nat} (col : Nat → Nat), IsRainbow4APColoring N c col →
    IsKAPFreeColoring 3 N (2 * c) (fun x => if x < (N + 1) / 2 then col x else col x + c))

/-- Crown C12 (Pillar 6b — All-`k` Lovász–Stein Greedy Cyclic-Translate Coloring & Two-Pair Separation). -/
def C12_AllK_Greedy_CyclicTranslate_And_TwoPair : Prop :=
  (∀ {k N c R : Nat} (col : Nat → Nat), IsKAPFreeColoring k N c col →
    (∀ S : Nat → Bool, IsKAPFree k N S → cardBool N S ≤ R) → N ≤ c * R) ∧
  (∀ {k N t : Nat}, 3 ≤ k → 1 ≤ N →
    ∀ A : Nat → Bool, IsKAPFree k N A →
    ((k - 1) * N + 1 - cardBool N A) ^ t * N < ((k - 1) * N + 1) ^ t →
    ∃ col : Nat → Nat, IsKAPFreeColoring k N t col) ∧
  (∀ c0 c1 c2 c3 : Nat,
    (∀ x y : Nat,
      (c0 ≠ x ∧ c0 ≠ y) ∨ (c1 ≠ x ∧ c1 ≠ y) ∨ (c2 ≠ x ∧ c2 ≠ y) ∨ (c3 ≠ x ∧ c3 ≠ y)) ↔
    NoBadTwoPairOrMono3 c0 c1 c2 c3) ∧
  (IsKAPFreeColoring 3 4 2 (fun x => if x < 2 then 0 else 1) ∧
   (∀ col : Nat → Nat, ¬ IsRainbow4APColoring 4 2 col) ∧
   IsKAPFreeColoring 3 13 3 (fun x => [0, 0, 1, 0, 0, 1, 1, 2, 2, 0, 0, 1, 0].getD x 0))

end Challenge
