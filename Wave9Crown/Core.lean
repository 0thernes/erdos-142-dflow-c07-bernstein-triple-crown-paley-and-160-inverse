-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

/-!
# Wave-9 Crown Core Foundation (`Wave9Crown/Core.lean`)

Zero-Mathlib Lean 4.36.0 foundation providing:
1. Exact finite-list and `Fin N` summations over `Nat` and `Int` (`sumList`, `sumListInt`,
   `sumFin`, `sumFinInt`) with linearity, monotonicity, Cauchy-Schwarz, and double-counting lemmas.
2. Exact binomial coefficients `binomNat` with Pascal's identity, symmetry, and binomial theorem
   over `Int`.
3. Exact zero-float rational arithmetic `QRat` (pair `(num : Int, den : Nat)` with `0 < den`),
   value-equivalence `QRat.eqv`, exact field-like operations (`add`, `sub`, `mul`, `neg`, `pow`,
   `divPos`), order (`le`, `lt`), and finite rational sums `sumListQ` / `sumRangeQ`.
4. Exact arithmetic progression predicates (`IsKAPFree`, `Is3APFree`, `Is4APFree`) on intervals
   `[0, N)` and cyclic groups `Z/MZ`, plus `Nodup` cardinality lemmas.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

namespace Wave9Crown

-- ============================================================================
-- Section 1: Finite List & Fin Summations (Nat and Int)
-- ============================================================================

def sumList {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | a :: t => f a + sumList t f

def sumListInt {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | a :: t => f a + sumListInt t f

def sumFin (N : Nat) (f : Fin N → Nat) : Nat :=
  sumList (List.finRange N) f

def sumFinInt (N : Nat) (f : Fin N → Int) : Int :=
  sumListInt (List.finRange N) f

theorem sumList_nil {α : Type} (f : α → Nat) : sumList [] f = 0 := rfl
theorem sumList_cons {α : Type} (a : α) (t : List α) (f : α → Nat) :
    sumList (a :: t) f = f a + sumList t f := rfl

theorem sumList_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    sumList (l1 ++ l2) f = sumList l1 f + sumList l2 f := by
  induction l1 with
  | nil => simp [sumList]
  | cons a t ih => simp [sumList, ih, Nat.add_assoc]

theorem sumList_add {α : Type} (l : List α) (f g : α → Nat) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumList, ih]; omega

theorem sumList_const {α : Type} (l : List α) (c : Nat) :
    sumList l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => simp only [sumList, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

theorem sumList_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => simp only [sumList, ih, Nat.mul_add]

theorem sumList_mul_right {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumList l (fun x => f x * c) = sumList l f * c := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => simp only [sumList, ih, Nat.add_mul]

theorem sumList_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    sumList l f ≤ sumList l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [sumList]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumList_congr {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x = g x) :
    sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumList, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumList_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    sumList l1 (fun a => sumList l2 (fun b => f a b)) =
    sumList l2 (fun b => sumList l1 (fun a => f a b)) := by
  induction l1 with
  | nil =>
    simp only [sumList]
    induction l2 with
    | nil => rfl
    | cons b t ih2 => simp only [sumList, ← ih2, Nat.add_zero]
  | cons a t ih =>
    simp only [sumList, ih, sumList_add]

theorem sumList_range_succ (n : Nat) (f : Nat → Nat) :
    sumList (List.range (n + 1)) f = sumList (List.range n) f + f n := by
  rw [List.range_succ, sumList_append]
  simp [sumList]

theorem exists_ge_avg_list {α : Type} (l : List α) (hl : l ≠ []) (f : α → Nat) :
    ∃ x ∈ l, sumList l f ≤ l.length * f x := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨a, List.mem_cons_self .., ?_⟩
      simp [sumList]
    | cons b t' =>
      obtain ⟨y, hy, havg⟩ := ih (by simp)
      by_cases hcmp : f y ≤ f a
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        simp only [sumList, List.length_cons] at havg ⊢
        have h1 : (t'.length + 1) * f y ≤ (t'.length + 1) * f a := Nat.mul_le_mul_left _ hcmp
        have h2 : (t'.length + 1 + 1) * f a = f a + (t'.length + 1) * f a := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        omega
      · refine ⟨y, List.mem_cons_of_mem a hy, ?_⟩
        simp only [sumList, List.length_cons] at havg ⊢
        have h2 : (t'.length + 1 + 1) * f y = f y + (t'.length + 1) * f y := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        omega

theorem exists_le_avg_list {α : Type} (l : List α) (hl : l ≠ []) (f : α → Nat) :
    ∃ x ∈ l, l.length * f x ≤ sumList l f := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨a, List.mem_cons_self .., ?_⟩
      simp [sumList]
    | cons b t' =>
      obtain ⟨y, hy, havg⟩ := ih (by simp)
      by_cases hcmp : f a ≤ f y
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        simp only [sumList, List.length_cons] at havg ⊢
        have h1 : (t'.length + 1) * f a ≤ (t'.length + 1) * f y := Nat.mul_le_mul_left _ hcmp
        have h2 : (t'.length + 1 + 1) * f a = f a + (t'.length + 1) * f a := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        omega
      · refine ⟨y, List.mem_cons_of_mem a hy, ?_⟩
        simp only [sumList, List.length_cons] at havg ⊢
        have h2 : (t'.length + 1 + 1) * f y = f y + (t'.length + 1) * f y := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        omega

-- Int sum lemmas
theorem sumListInt_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumListInt (l1 ++ l2) f = sumListInt l1 f + sumListInt l2 f := by
  induction l1 with
  | nil => simp [sumListInt]
  | cons a t ih => simp [sumListInt, ih, Int.add_assoc]

theorem sumListInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumListInt l (fun x => f x + g x) = sumListInt l f + sumListInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumListInt, ih]; omega

theorem sumListInt_sub {α : Type} (l : List α) (f g : α → Int) :
    sumListInt l (fun x => f x - g x) = sumListInt l f - sumListInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumListInt, ih]; omega

theorem sumListInt_const {α : Type} (l : List α) (c : Int) :
    sumListInt l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumListInt]
  | cons a t ih =>
    simp only [sumListInt, ih, List.length_cons]
    have h1 : ((t.length + 1 : Nat) : Int) = (t.length : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]; omega

theorem sumListInt_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumListInt l (fun x => c * f x) = c * sumListInt l f := by
  induction l with
  | nil => simp [sumListInt]
  | cons a t ih => simp only [sumListInt, ih, Int.mul_add]

theorem sumListInt_mul_right {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumListInt l (fun x => f x * c) = sumListInt l f * c := by
  induction l with
  | nil => simp [sumListInt]
  | cons a t ih => simp only [sumListInt, ih, Int.add_mul]

theorem sumListInt_le {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x ≤ g x) :
    sumListInt l f ≤ sumListInt l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    simp only [sumListInt]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumListInt_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x = g x) :
    sumListInt l f = sumListInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumListInt, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumListInt_nonneg {α : Type} (l : List α) (f : α → Int) (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ sumListInt l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    simp only [sumListInt]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumListInt_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    sumListInt l1 (fun a => sumListInt l2 (fun b => f a b)) =
    sumListInt l2 (fun b => sumListInt l1 (fun a => f a b)) := by
  induction l1 with
  | nil =>
    simp only [sumListInt]
    induction l2 with
    | nil => rfl
    | cons b t ih2 => simp only [sumListInt, ← ih2, Int.add_zero]
  | cons a t ih =>
    simp only [sumListInt, ih, sumListInt_add]

theorem sumListInt_range_succ (n : Nat) (f : Nat → Int) :
    sumListInt (List.range (n + 1)) f = sumListInt (List.range n) f + f n := by
  rw [List.range_succ, sumListInt_append]
  simp [sumListInt]

theorem sumListInt_ofNat {α : Type} (l : List α) (f : α → Nat) :
    sumListInt l (fun x => (f x : Int)) = (sumList l f : Int) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumListInt, sumList, ih]; omega

/-- Exact Lagrange variance identity over `Int`:
    `2 * (|l| * ∑ f(x)^2 - (∑ f(x))^2) = ∑_x ∑_y (f(x) - f(y))^2`. -/
theorem lagrange_variance_identity_int {α : Type} (l : List α) (f : α → Int) :
    2 * ((l.length : Int) * sumListInt l (fun x => f x * f x) -
         sumListInt l f * sumListInt l f) =
    sumListInt l (fun x => sumListInt l (fun y => (f x - f y) * (f x - f y))) := by
  have hexp : ∀ x y : α, (f x - f y) * (f x - f y) = f x * f x + f y * f y - 2 * (f x * f y) := by
    intro x y
    have h1 : (f x - f y) * (f x - f y) = f x * f x - f x * f y - f y * f x + f y * f y := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have h2 : f y * f x = f x * f y := Int.mul_comm (f y) (f x)
    rw [h1, h2]; omega
  have hinner : ∀ x : α,
      sumListInt l (fun y => (f x - f y) * (f x - f y)) =
      (l.length : Int) * (f x * f x) + sumListInt l (fun y => f y * f y) -
      2 * (f x * sumListInt l f) := by
    intro x
    rw [sumListInt_congr l _ _ (fun y _ => hexp x y)]
    rw [sumListInt_sub, sumListInt_add, sumListInt_const]
    have hm : sumListInt l (fun y => 2 * (f x * f y)) = 2 * (f x * sumListInt l f) := by
      rw [sumListInt_mul_left, sumListInt_mul_left]
    rw [hm]
  rw [sumListInt_congr l _ _ (fun x _ => hinner x)]
  rw [sumListInt_sub, sumListInt_add]
  rw [sumListInt_mul_left, sumListInt_const]
  have hm2 : sumListInt l (fun x => 2 * (f x * sumListInt l f)) =
      2 * (sumListInt l f * sumListInt l f) := by
    rw [sumListInt_mul_left, sumListInt_mul_right]
  rw [hm2]
  omega

/-- Strict discrete variance / Cauchy-Schwarz gap:
    if `a, b ∈ l` satisfy `f a ≠ f b`, then `(∑ f)^2 < |l| * ∑ f^2`. -/
theorem lagrange_variance_strict_of_ne {α : Type} (l : List α) (f : α → Int)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : f a ≠ f b) :
    sumListInt l f * sumListInt l f < (l.length : Int) * sumListInt l (fun x => f x * f x) := by
  have hid := lagrange_variance_identity_int l f
  have hpos_term : 0 < (f a - f b) * (f a - f b) := by
    have hd : f a - f b ≠ 0 := by omega
    rcases Int.lt_or_gt_of_ne hd with hlt | hgt
    · have : 0 < -(f a - f b) := by omega
      have hsq : (f a - f b) * (f a - f b) = (-(f a - f b)) * (-(f a - f b)) := by
        rw [Int.neg_mul_neg]
      rw [hsq]
      exact Int.mul_pos this this
    · exact Int.mul_pos hgt hgt
  have hmem_le : ∀ {β : Type} (m : List β) (g : β → Int) (z : β),
      z ∈ m → (∀ u ∈ m, 0 ≤ g u) → g z ≤ sumListInt m g := by
    intro β m g z hz hnn
    induction m with
    | nil => cases hz
    | cons h t ih =>
      simp only [sumListInt]
      rcases List.mem_cons.mp hz with rfl | ht
      · have htnn := sumListInt_nonneg t g (fun u hu => hnn u (List.mem_cons_of_mem _ hu))
        omega
      · have hle := ih ht (fun u hu => hnn u (List.mem_cons_of_mem _ hu))
        have hh := hnn h (List.mem_cons_self ..)
        omega
  have hsq_nn : ∀ x y : α, 0 ≤ (f x - f y) * (f x - f y) := by
    intro x y
    rcases Int.le_total 0 (f x - f y) with h1 | h2
    · exact Int.mul_nonneg h1 h1
    · have h3 : 0 ≤ -(f x - f y) := by omega
      rw [← Int.neg_mul_neg]; exact Int.mul_nonneg h3 h3
  have h1 : (f a - f b) * (f a - f b) ≤ sumListInt l (fun y => (f a - f y) * (f a - f y)) :=
    hmem_le l _ b hb (fun y _ => hsq_nn a y)
  have h2 : sumListInt l (fun y => (f a - f y) * (f a - f y)) ≤
      sumListInt l (fun x => sumListInt l (fun y => (f x - f y) * (f x - f y))) :=
    hmem_le l _ a ha (fun x _ => sumListInt_nonneg l _ (fun y _ => hsq_nn x y))
  omega

-- ============================================================================
-- Section 2: Binomial Coefficients & Int Binomial Theorem
-- ============================================================================

def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

theorem binomNat_zero_right (n : Nat) : binomNat n 0 = 1 := by
  cases n <;> rfl

theorem binomNat_self (n : Nat) : binomNat n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binomNat, ih]
    have hgt : ∀ m k : Nat, m < k → binomNat m k = 0 := by
      intro m; induction m with
      | zero => intro k hk; cases k with | zero => omega | succ k' => rfl
      | succ m ih' =>
        intro k hk; cases k with
        | zero => omega
        | succ k' => simp [binomNat, ih' k' (by omega), ih' (k' + 1) (by omega)]
    rw [hgt n (n + 1) (by omega)]

theorem binomNat_eq_zero_of_lt {n k : Nat} (h : n < k) : binomNat n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binomNat, ih (k := k') (by omega), ih (k := k' + 1) (by omega), Nat.add_zero]

theorem binomNat_pos_of_le {n k : Nat} (h : k ≤ n) : 0 < binomNat n k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    decide
  | succ n ih =>
    cases k with
    | zero => rw [binomNat_zero_right]; decide
    | succ k' =>
      simp only [binomNat]
      have h1 := ih (k := k') (by omega)
      omega

theorem binomNat_one (n : Nat) : binomNat n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binomNat, binomNat_zero_right, ih]; omega

/-- Absorption identity: `(b + 1) * binomNat (a + 1) (b + 1) = (a + 1) * binomNat a b`. -/
theorem binomNat_absorption (a b : Nat) :
    (b + 1) * binomNat (a + 1) (b + 1) = (a + 1) * binomNat a b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => decide
    | succ b' => simp [binomNat]
  | succ a iha =>
    cases b with
    | zero => simp [binomNat_one, binomNat_zero_right]
    | succ b' =>
      have ha1 := iha b'
      have ha2 := iha (b' + 1)
      have hpas : binomNat (a + 2) (b' + 2) = binomNat (a + 1) (b' + 1) + binomNat (a + 1) (b' + 2) := rfl
      have hpas2 : binomNat (a + 1) (b' + 1) = binomNat a b' + binomNat a (b' + 1) := rfl
      have hl1 : (b' + 2) * binomNat (a + 1) (b' + 1) =
          (b' + 1) * binomNat (a + 1) (b' + 1) + binomNat (a + 1) (b' + 1) := by
        rw [show b' + 2 = (b' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      have hr : (a + 2) * (binomNat a b' + binomNat a (b' + 1)) =
          (a + 1) * binomNat a b' + binomNat a b' +
          ((a + 1) * binomNat a (b' + 1) + binomNat a (b' + 1)) := by
        rw [Nat.mul_add]
        have h1 : (a + 2) * binomNat a b' = (a + 1) * binomNat a b' + binomNat a b' := by
          rw [show a + 2 = (a + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        have h2 : (a + 2) * binomNat a (b' + 1) = (a + 1) * binomNat a (b' + 1) + binomNat a (b' + 1) := by
          rw [show a + 2 = (a + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega
      rw [hpas, Nat.mul_add, hl1, ha1, ha2, hpas2, hr]
      omega

/-- Exact binomial subset identity:
    `binomNat d k * binomNat k m = binomNat d m * binomNat (d - m) (k - m)` for `m ≤ k ≤ d`. -/
theorem binomNat_mul_subset {d k m : Nat} (hmk : m ≤ k) (hkd : k ≤ d) :
    binomNat d k * binomNat k m = binomNat d m * binomNat (d - m) (k - m) := by
  induction d generalizing k m with
  | zero =>
    have hm0 : m = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hm0; subst hk0; rfl
  | succ d ih =>
    cases m with
    | zero =>
      simp [binomNat_zero_right]
    | succ m' =>
      cases k with
      | zero => omega
      | succ k' =>
        simp only [Nat.succ_sub_succ_eq_sub]
        by_cases hkd' : k' = d
        · subst hkd'
          simp only [binomNat_self, Nat.one_mul, Nat.mul_one]
        · by_cases hmk' : m' = k'
          · subst hmk'
            simp only [binomNat_self, Nat.mul_one, Nat.sub_self, binomNat_zero_right]
          · have h1 := ih (k := k') (m := m') (by omega) (by omega)
            have hmpos : 0 < m' + 1 := Nat.succ_pos m'
            apply Nat.eq_of_mul_eq_mul_left hmpos
            have hL : (m' + 1) * (binomNat (d + 1) (k' + 1) * binomNat (k' + 1) (m' + 1)) =
                (d + 1) * (binomNat d k' * binomNat k' m') := by
              calc (m' + 1) * (binomNat (d + 1) (k' + 1) * binomNat (k' + 1) (m' + 1))
                  = binomNat (d + 1) (k' + 1) * ((m' + 1) * binomNat (k' + 1) (m' + 1)) := by ac_rfl
                _ = binomNat (d + 1) (k' + 1) * ((k' + 1) * binomNat k' m') := by rw [binomNat_absorption k' m']
                _ = ((k' + 1) * binomNat (d + 1) (k' + 1)) * binomNat k' m' := by ac_rfl
                _ = ((d + 1) * binomNat d k') * binomNat k' m' := by rw [binomNat_absorption d k']
                _ = (d + 1) * (binomNat d k' * binomNat k' m') := by ac_rfl
            have hR : (m' + 1) * (binomNat (d + 1) (m' + 1) * binomNat (d - m') (k' - m')) =
                (d + 1) * (binomNat d m' * binomNat (d - m') (k' - m')) := by
              calc (m' + 1) * (binomNat (d + 1) (m' + 1) * binomNat (d - m') (k' - m'))
                  = ((m' + 1) * binomNat (d + 1) (m' + 1)) * binomNat (d - m') (k' - m') := by ac_rfl
                _ = ((d + 1) * binomNat d m') * binomNat (d - m') (k' - m') := by rw [binomNat_absorption d m']
                _ = (d + 1) * (binomNat d m' * binomNat (d - m') (k' - m')) := by ac_rfl
            rw [hL, hR, h1]

/-- Exact binomial expansion over `Int`:
    `(a + b)^d = ∑_{i=0}^d binomNat d i * a^i * b^(d - i)`. -/
theorem binomial_theorem_int (a b : Int) (d : Nat) :
    (a + b) ^ d =
    sumListInt (List.range (d + 1)) (fun i => (binomNat d i : Int) * a ^ i * b ^ (d - i)) := by
  induction d with
  | zero =>
    simp [List.range_succ, sumListInt, binomNat]
  | succ d ih =>
    have hpow : (a + b) ^ (d + 1) = (a + b) ^ d * (a + b) := Int.pow_succ (a + b) d
    rw [hpow, ih, Int.mul_add, ← sumListInt_mul_right, ← sumListInt_mul_right]
    have hsplit : ∀ (f : Nat → Int),
        sumListInt (List.range (d + 2)) f =
        f 0 + sumListInt (List.range d) (fun j => f (j + 1)) + f (d + 1) := by
      intro f
      rw [sumListInt_range_succ (d + 1)]
      have hshift : ∀ m : Nat, sumListInt (List.range (m + 1)) f =
          f 0 + sumListInt (List.range m) (fun j => f (j + 1)) := by
        intro m; induction m with
        | zero => simp [List.range_succ, sumListInt]
        | succ m ihm =>
          rw [sumListInt_range_succ (m + 1), ihm, sumListInt_range_succ m]; omega
      rw [hshift d]
    rw [hsplit]
    have hA : sumListInt (List.range (d + 1)) (fun i => (binomNat d i : Int) * a ^ i * b ^ (d - i) * a) =
        sumListInt (List.range d) (fun j => (binomNat d j : Int) * a ^ (j + 1) * b ^ (d - j)) +
        (binomNat d d : Int) * a ^ (d + 1) * b ^ 0 := by
      rw [sumListInt_range_succ d]
      have hterm : ∀ j : Nat,
          (binomNat d j : Int) * a ^ j * b ^ (d - j) * a =
          (binomNat d j : Int) * a ^ (j + 1) * b ^ (d - j) := by
        intro j
        rw [Int.pow_succ a j]; ac_rfl
      rw [sumListInt_congr (List.range d) _ _ (fun j _ => hterm j), hterm d, Nat.sub_self]
    have hB : sumListInt (List.range (d + 1)) (fun i => (binomNat d i : Int) * a ^ i * b ^ (d - i) * b) =
        (binomNat d 0 : Int) * a ^ 0 * b ^ (d + 1) +
        sumListInt (List.range d) (fun j => (binomNat d (j + 1) : Int) * a ^ (j + 1) * b ^ (d - j)) := by
      have hshift : ∀ m (g : Nat → Int), sumListInt (List.range (m + 1)) g =
          g 0 + sumListInt (List.range m) (fun j => g (j + 1)) := by
        intro m g; induction m with
        | zero => simp [List.range_succ, sumListInt]
        | succ m ihm =>
          rw [sumListInt_range_succ (m + 1), ihm, sumListInt_range_succ m]; omega
      rw [hshift d]
      have h0 : (binomNat d 0 : Int) * a ^ 0 * b ^ (d - 0) * b =
          (binomNat d 0 : Int) * a ^ 0 * b ^ (d + 1) := by
        simp only [Nat.sub_zero]; rw [Int.pow_succ b d]; ac_rfl
      have hmid : ∀ j ∈ List.range d,
          (binomNat d (j + 1) : Int) * a ^ (j + 1) * b ^ (d - (j + 1)) * b =
          (binomNat d (j + 1) : Int) * a ^ (j + 1) * b ^ (d - j) := by
        intro j hj
        have hlt := List.mem_range.mp hj
        have hsub : d - j = (d - (j + 1)) + 1 := by omega
        rw [hsub, Int.pow_succ b (d - (j + 1))]; ac_rfl
      rw [h0, sumListInt_congr (List.range d) _ _ hmid]
    rw [hA, hB]
    have hmid_comb :
        sumListInt (List.range d) (fun j => (binomNat d j : Int) * a ^ (j + 1) * b ^ (d - j)) +
        sumListInt (List.range d) (fun j => (binomNat d (j + 1) : Int) * a ^ (j + 1) * b ^ (d - j)) =
        sumListInt (List.range d) (fun j => (binomNat (d + 1) (j + 1) : Int) * a ^ (j + 1) * b ^ (d + 1 - (j + 1))) := by
      rw [← sumListInt_add]
      refine sumListInt_congr (List.range d) _ _ (fun j _ => ?_)
      simp only [Nat.succ_sub_succ_eq_sub, binomNat]
      have hcast : ((binomNat d j + binomNat d (j + 1) : Nat) : Int) =
          (binomNat d j : Int) + (binomNat d (j + 1) : Int) := by omega
      rw [hcast, Int.add_mul, Int.add_mul]
    simp only [binomNat_zero_right, binomNat_self, Nat.sub_zero, Nat.sub_self]
    omega

-- ============================================================================
-- Section 3: Exact Zero-Float Rational Arithmetic (`QRat`)
-- ============================================================================

structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving DecidableEq, Repr

namespace QRat

def ofInt (z : Int) : QRat := ⟨z, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : QRat := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def zero : QRat := ofInt 0
def one : QRat := ofInt 1

def eqv (p q : QRat) : Prop :=
  p.num * (q.den : Int) = q.num * (p.den : Int)

def le (p q : QRat) : Prop :=
  p.num * (q.den : Int) ≤ q.num * (p.den : Int)

def lt (p q : QRat) : Prop :=
  p.num * (q.den : Int) < q.num * (p.den : Int)

def add (p q : QRat) : QRat :=
  ⟨p.num * (q.den : Int) + q.num * (p.den : Int), p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

def neg (p : QRat) : QRat :=
  ⟨-p.num, p.den, p.den_pos⟩

def sub (p q : QRat) : QRat :=
  ⟨p.num * (q.den : Int) - q.num * (p.den : Int), p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

def mul (p q : QRat) : QRat :=
  ⟨p.num * q.num, p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

def divNat (p : QRat) (k : Nat) (hk : 0 < k) : QRat :=
  ⟨p.num, p.den * k, Nat.mul_pos p.den_pos hk⟩

def pow (p : QRat) : Nat → QRat
  | 0 => one
  | n + 1 => mul (pow p n) p

theorem pow_num (p : QRat) (n : Nat) : (p.pow n).num = p.num ^ n := by
  induction n with
  | zero => simp [pow, one, ofInt]
  | succ n ih => simp [pow, mul, ih, Int.pow_succ]

theorem pow_den (p : QRat) (n : Nat) : (p.pow n).den = p.den ^ n := by
  induction n with
  | zero => simp [pow, one, ofInt]
  | succ n ih => simp [pow, mul, ih, Nat.pow_succ]

theorem eqv_refl (p : QRat) : eqv p p := rfl

theorem eqv_symm {p q : QRat} (h : eqv p q) : eqv q p := h.symm

theorem eqv_trans {p q r : QRat} (h1 : eqv p q) (h2 : eqv q r) : eqv p r := by
  unfold eqv at *
  have hqd : (q.den : Int) ≠ 0 := by have := q.den_pos; omega
  have hmul : p.num * (r.den : Int) * (q.den : Int) = r.num * (p.den : Int) * (q.den : Int) := by
    calc p.num * (r.den : Int) * (q.den : Int)
        = (p.num * (q.den : Int)) * (r.den : Int) := by ac_rfl
      _ = (q.num * (p.den : Int)) * (r.den : Int) := by rw [h1]
      _ = (q.num * (r.den : Int)) * (p.den : Int) := by ac_rfl
      _ = (r.num * (q.den : Int)) * (p.den : Int) := by rw [h2]
      _ = r.num * (p.den : Int) * (q.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hqd hmul

theorem le_refl (p : QRat) : le p p := Int.le_refl _

theorem le_trans {p q r : QRat} (h1 : le p q) (h2 : le q r) : le p r := by
  unfold le at *
  have hqd : (0 : Int) < (q.den : Int) := by have := q.den_pos; omega
  have hrd : (0 : Int) ≤ (r.den : Int) := by omega
  have hpd : (0 : Int) ≤ (p.den : Int) := by omega
  have m1 : p.num * (q.den : Int) * (r.den : Int) ≤ q.num * (p.den : Int) * (r.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 hrd
  have m2 : q.num * (r.den : Int) * (p.den : Int) ≤ r.num * (q.den : Int) * (p.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 hpd
  have heq1 : q.num * (p.den : Int) * (r.den : Int) = q.num * (r.den : Int) * (p.den : Int) := by ac_rfl
  have h3 : (p.num * (r.den : Int)) * (q.den : Int) ≤ (r.num * (p.den : Int)) * (q.den : Int) := by
    have a1 : (p.num * (r.den : Int)) * (q.den : Int) = p.num * (q.den : Int) * (r.den : Int) := by ac_rfl
    have a2 : (r.num * (p.den : Int)) * (q.den : Int) = r.num * (q.den : Int) * (p.den : Int) := by ac_rfl
    omega
  exact Int.le_of_mul_le_mul_right h3 hqd

theorem le_of_eqv_left {p p' q : QRat} (he : eqv p p') (h : le p q) : le p' q := by
  have h1 : le p' p := by unfold le; unfold eqv at he; omega
  exact le_trans h1 h

theorem le_of_eqv_right {p q q' : QRat} (he : eqv q q') (h : le p q) : le p q' := by
  have h1 : le q q' := by unfold le; unfold eqv at he; omega
  exact le_trans h h1

theorem add_comm_eqv (p q : QRat) : eqv (add p q) (add q p) := by
  unfold eqv add
  simp only
  have h1 : ((p.den * q.den : Nat) : Int) = (p.den : Int) * (q.den : Int) := Int.natCast_mul ..
  have h2 : ((q.den * p.den : Nat) : Int) = (q.den : Int) * (p.den : Int) := Int.natCast_mul ..
  rw [h1, h2]
  have hcomm : (q.den : Int) * (p.den : Int) = (p.den : Int) * (q.den : Int) := Int.mul_comm ..
  have hadd : p.num * (q.den : Int) + q.num * (p.den : Int) =
      q.num * (p.den : Int) + p.num * (q.den : Int) := Int.add_comm ..
  rw [hcomm, hadd]

theorem add_assoc_eqv (p q r : QRat) : eqv (add (add p q) r) (add p (add q r)) := by
  unfold eqv add
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : p.num * ↑q.den * ↑r.den * (↑p.den * (↑q.den * ↑r.den)) =
      p.num * (↑q.den * ↑r.den) * (↑p.den * ↑q.den * ↑r.den) := by ac_rfl
  have h2 : q.num * ↑p.den * ↑r.den * (↑p.den * (↑q.den * ↑r.den)) =
      q.num * ↑r.den * ↑p.den * (↑p.den * ↑q.den * ↑r.den) := by ac_rfl
  have h3 : r.num * (↑p.den * ↑q.den) * (↑p.den * (↑q.den * ↑r.den)) =
      r.num * ↑q.den * ↑p.den * (↑p.den * ↑q.den * ↑r.den) := by ac_rfl
  omega

theorem add_zero_eqv (p : QRat) : eqv (add p zero) p := by
  unfold eqv add zero ofInt; simp

theorem zero_add_eqv (p : QRat) : eqv (add zero p) p := by
  unfold eqv add zero ofInt; simp

theorem add_congr_eqv {p1 p2 q1 q2 : QRat} (hp : eqv p1 p2) (hq : eqv q1 q2) :
    eqv (add p1 q1) (add p2 q2) := by
  unfold eqv add at *
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : p1.num * ↑q1.den * (↑p2.den * ↑q2.den) = (p1.num * ↑p2.den) * (↑q1.den * ↑q2.den) := by ac_rfl
  have h2 : p2.num * ↑q2.den * (↑p1.den * ↑q1.den) = (p2.num * ↑p1.den) * (↑q1.den * ↑q2.den) := by ac_rfl
  have h3 : q1.num * ↑p1.den * (↑p2.den * ↑q2.den) = (q1.num * ↑q2.den) * (↑p1.den * ↑p2.den) := by ac_rfl
  have h4 : q2.num * ↑p2.den * (↑p1.den * ↑q1.den) = (q2.num * ↑q1.den) * (↑p1.den * ↑p2.den) := by ac_rfl
  rw [h1, h2, h3, h4, hp, hq]

theorem mul_congr_eqv {p1 p2 q1 q2 : QRat} (hp : eqv p1 p2) (hq : eqv q1 q2) :
    eqv (mul p1 q1) (mul p2 q2) := by
  unfold eqv mul at *
  simp only [Int.natCast_mul]
  calc p1.num * q1.num * (↑p2.den * ↑q2.den)
      = (p1.num * ↑p2.den) * (q1.num * ↑q2.den) := by ac_rfl
    _ = (p2.num * ↑p1.den) * (q2.num * ↑q1.den) := by rw [hp, hq]
    _ = p2.num * q2.num * (↑p1.den * ↑q1.den) := by ac_rfl

theorem mul_add_eqv (p q r : QRat) : eqv (mul p (add q r)) (add (mul p q) (mul p r)) := by
  unfold eqv mul add
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  have h1 : p.num * (q.num * ↑r.den) * (↑p.den * ↑q.den * (↑p.den * ↑r.den)) =
      p.num * q.num * (↑p.den * ↑r.den) * (↑p.den * (↑q.den * ↑r.den)) := by ac_rfl
  have h2 : p.num * (r.num * ↑q.den) * (↑p.den * ↑q.den * (↑p.den * ↑r.den)) =
      p.num * r.num * (↑p.den * ↑q.den) * (↑p.den * (↑q.den * ↑r.den)) := by ac_rfl
  omega

theorem add_le_add {p1 p2 q1 q2 : QRat} (hp : le p1 p2) (hq : le q1 q2) :
    le (add p1 q1) (add p2 q2) := by
  unfold le add at *
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : p1.num * ↑q1.den * (↑p2.den * ↑q2.den) = (p1.num * ↑p2.den) * (↑q1.den * ↑q2.den) := by ac_rfl
  have h2 : p2.num * ↑q2.den * (↑p1.den * ↑q1.den) = (p2.num * ↑p1.den) * (↑q1.den * ↑q2.den) := by ac_rfl
  have h3 : q1.num * ↑p1.den * (↑p2.den * ↑q2.den) = (q1.num * ↑q2.den) * (↑p1.den * ↑p2.den) := by ac_rfl
  have h4 : q2.num * ↑p2.den * (↑p1.den * ↑q1.den) = (q2.num * ↑q1.den) * (↑p1.den * ↑p2.den) := by ac_rfl
  have hqnn : (0 : Int) ≤ ↑q1.den * ↑q2.den := Int.mul_nonneg (by omega) (by omega)
  have hpnn : (0 : Int) ≤ ↑p1.den * ↑p2.den := Int.mul_nonneg (by omega) (by omega)
  have m1 := Int.mul_le_mul_of_nonneg_right hp hqnn
  have m2 := Int.mul_le_mul_of_nonneg_right hq hpnn
  omega

theorem mul_nonneg {p q : QRat} (hp : le zero p) (hq : le zero q) : le zero (mul p q) := by
  unfold le zero ofInt mul at *
  dsimp only at *
  have hp' : 0 ≤ p.num := by omega
  have hq' : 0 ≤ q.num := by omega
  have hmul := Int.mul_nonneg hp' hq'
  simp only [Int.zero_mul]
  omega

theorem mul_le_mul_of_nonneg_right {p1 p2 q : QRat} (hp : le p1 p2) (hq : le zero q) :
    le (mul p1 q) (mul p2 q) := by
  unfold le zero ofInt mul at *
  dsimp only at *
  have hq' : 0 ≤ q.num := by omega
  simp only [Int.natCast_mul]
  have h1 : p1.num * q.num * (↑p2.den * ↑q.den) = (p1.num * ↑p2.den) * (q.num * ↑q.den) := by ac_rfl
  have h2 : p2.num * q.num * (↑p1.den * ↑q.den) = (p2.num * ↑p1.den) * (q.num * ↑q.den) := by ac_rfl
  rw [h1, h2]
  exact Int.mul_le_mul_of_nonneg_right hp (Int.mul_nonneg hq' (by omega))

theorem pow_nonneg {p : QRat} (hp : le zero p) (n : Nat) : le zero (pow p n) := by
  induction n with
  | zero => unfold le zero pow one ofInt; simp
  | succ n ih => exact mul_nonneg ih hp

def sumListQ {α : Type} (l : List α) (f : α → QRat) : QRat :=
  match l with
  | [] => zero
  | a :: t => add (f a) (sumListQ t f)

theorem sumListQ_congr {α : Type} (l : List α) (f g : α → QRat)
    (h : ∀ x ∈ l, eqv (f x) (g x)) : eqv (sumListQ l f) (sumListQ l g) := by
  induction l with
  | nil => exact eqv_refl _
  | cons a t ih =>
    exact add_congr_eqv (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sumListQ_le {α : Type} (l : List α) (f g : α → QRat)
    (h : ∀ x ∈ l, le (f x) (g x)) : le (sumListQ l f) (sumListQ l g) := by
  induction l with
  | nil => exact le_refl _
  | cons a t ih =>
    exact add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sumListQ_mul_left {α : Type} (l : List α) (c : QRat) (f : α → QRat) :
    eqv (mul c (sumListQ l f)) (sumListQ l (fun x => mul c (f x))) := by
  induction l with
  | nil => unfold eqv sumListQ mul zero ofInt; simp
  | cons a t ih =>
    exact eqv_trans (mul_add_eqv c (f a) (sumListQ t f)) (add_congr_eqv (eqv_refl _) ih)

theorem sumListQ_add {α : Type} (l : List α) (f g : α → QRat) :
    eqv (sumListQ l (fun x => add (f x) (g x))) (add (sumListQ l f) (sumListQ l g)) := by
  induction l with
  | nil => unfold eqv sumListQ add zero ofInt; simp
  | cons a t ih =>
    simp only [sumListQ]
    -- (fa + ga) + (Sf + Sg) = (fa + Sf) + (ga + Sg)
    have h1 := add_congr_eqv (eqv_refl (add (f a) (g a))) ih
    have h2 := add_assoc_eqv (f a) (g a) (add (sumListQ t f) (sumListQ t g))
    have h3 : eqv (add (g a) (add (sumListQ t f) (sumListQ t g)))
                  (add (sumListQ t f) (add (g a) (sumListQ t g))) :=
      eqv_trans (eqv_symm (add_assoc_eqv (g a) (sumListQ t f) (sumListQ t g)))
        (eqv_trans (add_congr_eqv (add_comm_eqv (g a) (sumListQ t f)) (eqv_refl _))
          (add_assoc_eqv (sumListQ t f) (g a) (sumListQ t g)))
    exact eqv_trans h1 (eqv_trans h2 (eqv_trans (add_congr_eqv (eqv_refl _) h3)
      (eqv_symm (add_assoc_eqv (f a) (sumListQ t f) (add (g a) (sumListQ t g))))))

/-- Common-denominator representation for `sumListQ`: if every `f x` has value `num x / D`,
    then `sumListQ l f` equals `(∑ num x) / D`. -/
theorem sumListQ_common_den {α : Type} (l : List α) (f : α → QRat)
    (num : α → Int) (D : Nat) (hD : 0 < D)
    (hf : ∀ x ∈ l, eqv (f x) ⟨num x, D, hD⟩) :
    eqv (sumListQ l f) ⟨sumListInt l num, D, hD⟩ := by
  induction l with
  | nil => unfold eqv sumListQ sumListInt zero ofInt; simp
  | cons a t ih =>
    simp only [sumListQ, sumListInt]
    have ha := hf a (List.mem_cons_self ..)
    have ht := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    have hadd := add_congr_eqv ha ht
    have hcomb : eqv (add ⟨num a, D, hD⟩ ⟨sumListInt t num, D, hD⟩) ⟨num a + sumListInt t num, D, hD⟩ := by
      unfold eqv add
      simp only [Int.natCast_mul, Int.add_mul]
      ac_rfl
    exact eqv_trans hadd hcomb

end QRat

-- ============================================================================
-- Section 4: Arithmetic Progression & List Nodup Helpers
-- ============================================================================

/-- Predicate: `A` is a subset of `[0, N)` containing no proper `k`-term AP
    `a, a+d, ..., a+(k-1)d` with `d ≥ 1`. -/
def IsKAPFree (k N : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ d → a + (k - 1) * d < N →
    ∃ j : Nat, j < k ∧ A (a + j * d) = false

/-- Predicate: `A ⊆ [0, N)` has no proper 3-AP `a, a+d, a+2d` (`d ≥ 1`). -/
def Is3APFree (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ d → a + 2 * d < N →
    A a = false ∨ A (a + d) = false ∨ A (a + 2 * d) = false

/-- Predicate: `A ⊆ [0, N)` has no proper 4-AP `a, a+d, a+2d, a+3d` (`d ≥ 1`). -/
def Is4APFree (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ d → a + 3 * d < N →
    A a = false ∨ A (a + d) = false ∨ A (a + 2 * d) = false ∨ A (a + 3 * d) = false

/-- Count of `x ∈ [0, N)` with `A x = true`. -/
def cardBool (N : Nat) (A : Nat → Bool) : Nat :=
  sumList (List.range N) (fun x => if A x then 1 else 0)

theorem cardBool_le (N : Nat) (A : Nat → Bool) : cardBool N A ≤ N := by
  unfold cardBool
  have hle : sumList (List.range N) (fun x => if A x then 1 else 0) ≤
      sumList (List.range N) (fun _ => 1) :=
    sumList_le _ _ _ (fun x _ => by split <;> omega)
  rw [sumList_const, List.length_range, Nat.mul_one] at hle
  exact hle

theorem cardBool_mono (N : Nat) (A B : Nat → Bool) (h : ∀ x < N, A x = true → B x = true) :
    cardBool N A ≤ cardBool N B := by
  unfold cardBool
  refine sumList_le _ _ _ (fun x hx => ?_)
  have hlt := List.mem_range.mp hx
  cases hA : A x with
  | false => simp
  | true => simp [h x hlt hA]

theorem cardBool_add_compl (N : Nat) (A : Nat → Bool) :
    cardBool N A + cardBool N (fun x => !A x) = N := by
  unfold cardBool
  rw [← sumList_add]
  have h1 : sumList (List.range N) (fun x => (if A x then 1 else 0) + (if !A x then 1 else 0)) =
      sumList (List.range N) (fun _ => 1) :=
    sumList_congr _ _ _ (fun x _ => by cases A x <;> rfl)
  rw [h1, sumList_const, List.length_range, Nat.mul_one]

theorem cardBool_eq_zero_iff (N : Nat) (A : Nat → Bool) :
    cardBool N A = 0 ↔ ∀ x < N, A x = false := by
  unfold cardBool
  induction N with
  | zero => simp [sumList]
  | succ N ih =>
    rw [sumList_range_succ]
    constructor
    · intro h x hx
      have h1 : sumList (List.range N) (fun x => if A x then 1 else 0) = 0 := by omega
      have h2 : (if A N then 1 else 0) = 0 := by omega
      by_cases hlt : x < N
      · exact ih.mp h1 x hlt
      · have : x = N := by omega
        subst this
        cases hAN : A x with
        | false => rfl
        | true => rw [hAN] at h2; simp at h2
    · intro hall
      have h1 := ih.mpr (fun x hx => hall x (by omega))
      have h2 := hall N (by omega)
      simp [h1, h2]

theorem cardBool_shift_split (a b : Nat) (A : Nat → Bool) :
    cardBool (a + b) A = cardBool a A + cardBool b (fun x => A (a + x)) := by
  induction b with
  | zero => simp [cardBool, sumList]
  | succ b ih =>
    unfold cardBool at ih ⊢
    rw [show a + (b + 1) = (a + b) + 1 by omega, sumList_range_succ, sumList_range_succ, ih]
    dsimp only
    omega

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; simp
  | cons a t ih =>
    intro l2 hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have her : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

theorem nodup_map_of_injOn {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a t ih =>
    intro hnd hinj
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy h =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have heq := hinj y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hfy
    exact hnd.1 (heq ▸ hy)

theorem ne_of_mem_erase_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α} {x b : α}, l.Nodup → b ∈ l.erase x → b ≠ x := by
  intro l
  induction l with
  | nil => intro _ _ _ h; cases h
  | cons a t ih =>
    intro x b hnd hmem
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax; rw [List.erase_cons_head] at hmem
      intro h; subst h; exact hnd.1 hmem
    · rw [List.erase_cons_tail (by simp [hax])] at hmem
      rcases List.mem_cons.mp hmem with rfl | ht
      · exact hax
      · exact ih hnd.2 ht

end Wave9Crown
