-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import Wave9Crown.P05_PaleyCore

/-!
# Pillar 5 Stateless Chunked Pure-Kernel Paley–Sárközy Verifier

Partitions the root involutive `τ(x) = g - x mod p` sweep of `checkSym` into stateless intervals
`[lo, hi)` using `availFrom p g lo V = V.filter (fun x => lo ≤ x && lo ≤ tau p g x)`, enabling
incremental, checkpointed, parallelizable pure-kernel (`decide +kernel`, zero `native_decide`,
choice-free `[propext, Quot.sound]`) verification of large Paley primes (`p = 733..881`) without
re-running `peelKFast` at every root vertex and without recomputing `qrMaskOf p` per chunk.
-/

namespace Wave9Crown.P05Paley

def availFrom (p g lo : Nat) (V : List Nat) : List Nat :=
  V.filter (fun x => decide (lo ≤ x) && decide (lo ≤ tau p g x))

def checkHeader (p s g m M : Nat) (V W : List Nat) : Bool :=
  isPrimeBool p && (p % 4 == 1) && (s < p) && ((s * s) % p == p - 1) &&
  (g < p) && (g != 0) && ((M / (2 ^ g)) % 2 == 0) && (2 ≤ m) &&
  (M == qrMaskOf p) &&
  (V == commonQNRsMask p M g) &&
  W.Nodup && W.all (fun a => a < p) &&
  W.all (fun a => W.all (fun b => if a == b then true else adjMask M a b)) &&
  (W.length == m)

def checkChunk (p g k lo hi M : Nat) (V : List Nat) : Bool :=
  let adj := adjMask M
  (V.filter (fun v => decide (lo ≤ v) && decide (v < hi) && decide (v ≤ tau p g v))).all
    (fun v => !hasCliqueFast adj k (((availFrom p g v V).erase v).filter (fun u => adj v u)))

def checkTail (p g k hi M : Nat) (V : List Nat) : Bool :=
  (peelKFast (adjMask M) k (availFrom p g hi V)).isEmpty

private def minNatList : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: rest => min x (minNatList (y :: rest))

private theorem minNatList_mem : ∀ (L : List Nat), L ≠ [] → minNatList L ∈ L := by
  intro L
  match L with
  | [] => intro h; exact absurd rfl h
  | [x] => intro _; exact List.mem_cons_self ..
  | x :: y :: rest =>
    intro _
    simp only [minNatList]
    have hih := minNatList_mem (y :: rest) (by simp)
    by_cases hle : x ≤ minNatList (y :: rest)
    · rw [Nat.min_eq_left hle]; exact List.mem_cons_self ..
    · rw [Nat.min_eq_right (by omega)]; exact List.mem_cons_of_mem x hih

private theorem minNatList_le : ∀ (L : List Nat) (z : Nat), z ∈ L → minNatList L ≤ z := by
  intro L
  match L with
  | [] => intro _ h; cases h
  | [x] =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact Nat.le_refl _
    · cases h
  | x :: y :: rest =>
    intro z hz
    simp only [minNatList]
    rcases List.mem_cons.mp hz with rfl | h
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (minNatList_le (y :: rest) z h)

/-- Complete soundness of stateless chunked pure-kernel Paley–Sárközy verification. -/
theorem exact_sarkozy_of_chunks {p s g m M hiEnd : Nat} {V W : List Nat}
    (hHead : checkHeader p s g m M V W = true)
    (hChunks : ∀ v : Nat, v < hiEnd →
      ∃ lo hi : Nat, lo ≤ v ∧ v < hi ∧ checkChunk p g (m - 2) lo hi M V = true)
    (hTail : checkTail p g (m - 2) hiEnd M V = true) :
    (IsSqDiffFree p W ∧ W.length = m) ∧ (∀ A : List Nat, IsSqDiffFree p A → A.length ≤ m) := by
  unfold checkHeader at hHead
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
    List.all_eq_true] at hHead
  have hp' := isPrimeNat_of_bool hHead.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hmod4 := hHead.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hs := hHead.1.1.1.1.1.1.1.1.1.1.1.2
  have hss := hHead.1.1.1.1.1.1.1.1.1.1.2
  have hglt := hHead.1.1.1.1.1.1.1.1.1.2
  have hgne0 := hHead.1.1.1.1.1.1.1.1.2
  have hgnqr_bit := hHead.1.1.1.1.1.1.1.2
  have hm2 := hHead.1.1.1.1.1.1.2
  have hMeq := hHead.1.1.1.1.1.2
  have hVeq := hHead.1.1.1.1.2
  have hWnd := hHead.1.1.1.2
  have hWlt := hHead.1.1.2
  have hWadj := hHead.1.2
  have hWlen := hHead.2
  subst hMeq
  subst hVeq
  have hodd : p % 2 = 1 := by omega
  have hp_pos : 0 < p := by have := hp'.1; omega
  let M0 := qrMaskOf p
  let adj := adjMask M0
  let V0 := commonQNRsMask p M0 g
  have hg' : IsQNR p g := by
    have hnot : ¬ IsQR p g := (qrMaskOf_bit_iff hp' hodd hglt).mp (beq_iff_eq.mpr hgnqr_bit)
    refine ⟨by rw [Nat.mod_eq_of_lt hglt]; exact hgne0,
      fun hsq => hnot ⟨by rw [Nat.mod_eq_of_lt hglt]; exact hgne0, hsq⟩⟩
  have hW' : IsSqDiffFree p W := by
    refine ⟨⟨hWnd, hWlt⟩, fun a ha b hb hab => ?_⟩
    have hall := hWadj a ha b hb
    simp only [hab, ↓reduceIte] at hall
    exact (adjMask_iff hp' hodd hs hss (hWlt a ha) (hWlt b hb) hab).mp hall
  refine ⟨⟨hW', hWlen⟩, fun A hA => ?_⟩
  by_cases hlen : A.length ≤ 2
  · omega
  · cases A with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons a0 rest =>
      cases rest with
      | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
      | cons a1 rest' =>
        have ha0lt : a0 < p := hA.1.2 a0 (List.mem_cons_self ..)
        have ha1lt : a1 < p := hA.1.2 a1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hne01 : a1 ≠ a0 := by
          have hnd := (List.nodup_cons.mp hA.1.1).1
          intro h'; subst h'; exact hnd (List.mem_cons_self ..)
        let A1 := (a0 :: a1 :: rest').map (fun x => (x + (p - a0)) % p)
        have hA1 : IsSqDiffFree p A1 := sqDiffFree_translate hp_pos hA
        have h0_mem : 0 ∈ A1 :=
          List.mem_map.mpr ⟨a0, List.mem_cons_self .., by rw [Nat.add_sub_of_le (by omega), Nat.mod_self]⟩
        let d := (a1 + (p - a0)) % p
        have hd_mem : d ∈ A1 :=
          List.mem_map.mpr ⟨a1, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
        have hd0 : d % p ≠ 0 := by
          rw [Nat.mod_mod]; intro h0
          by_cases hle : a0 ≤ a1
          · have : (a1 + (p - a0)) % p = a1 - a0 := by
              rw [show a1 + (p - a0) = (a1 - a0) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
        have hd_ne0 : d ≠ 0 := by intro h'; rw [h', Nat.zero_mod] at hd0; exact hd0 rfl
        have hd_qnr : IsQNR p d := by
          refine ⟨hd0, fun hsq => ?_⟩
          have hd_eq : (d + p - 0) % p = d := by
            rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)]
          exact hA1.2 d hd_mem 0 h0_mem hd_ne0 (by rw [hd_eq]; exact ⟨hd0, hsq⟩)
        obtain ⟨di, _, hdi_inv⟩ := prime_exists_inv hp' hd0
        have hdi_qnr : IsQNR p di := inv_qnr_is_qnr hp' hd_qnr hdi_inv
        let r := (g * di) % p
        have hr_qr : IsQR p r := qnr_mul_qnr_is_qr hp' hodd hg' hdi_qnr
        let A2 := A1.map (fun x => (r * x) % p)
        have hA2 : IsSqDiffFree p A2 := sqDiffFree_scale_qr hp' hr_qr hA1
        have h0_A2 : 0 ∈ A2 := List.mem_map.mpr ⟨0, h0_mem, by simp⟩
        have hg_A2 : g ∈ A2 := by
          refine List.mem_map.mpr ⟨d, hd_mem, ?_⟩
          calc (r * d) % p = (((g * di) % p) * d) % p := rfl
            _ = (((g * di) % p) % p * (d % p)) % p := Nat.mul_mod _ _ p
            _ = ((g * di) % p * (d % p)) % p := by rw [Nat.mod_mod]
            _ = ((g * di) * d) % p := (Nat.mul_mod _ _ p).symm
            _ = (g * (d * di)) % p := by rw [Nat.mul_assoc, Nat.mul_comm di d]
            _ = (g % p * ((d * di) % p)) % p := Nat.mul_mod _ _ p
            _ = (g % p * 1) % p := by rw [hdi_inv]
            _ = g := by rw [Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hglt]
        let B := (A2.erase 0).erase g
        have hB_nd : B.Nodup := List.Nodup.erase g (List.Nodup.erase 0 hA2.1.1)
        have hV_mem_iff : ∀ x, x ∈ V0 ↔ x < p ∧ x ≠ 0 ∧ x ≠ g ∧ ¬ IsQR p x ∧ ¬ IsQR p ((x + p - g) % p) := by
          intro x; dsimp only [V0]; unfold commonQNRsMask
          rw [List.mem_filter, List.mem_range]
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
          constructor
          · rintro ⟨hx, ⟨⟨⟨hx0, hxg⟩, hq1⟩, hq2⟩⟩
            have h1 := (qrMaskOf_bit_iff hp' hodd hx).mp hq1
            have h2 := (adjMask_iff hp' hodd hs hss hx hglt hxg).mp hq2
            exact ⟨hx, hx0, hxg, h1, h2⟩
          · rintro ⟨hx, hx0, hxg, h1, h2⟩
            exact ⟨hx, ⟨⟨⟨hx0, hxg⟩, (qrMaskOf_bit_iff hp' hodd hx).mpr h1⟩,
                        (adjMask_iff hp' hodd hs hss hx hglt hxg).mpr h2⟩⟩
        have hV_inv : ∀ x ∈ V0, x < p ∧ tau p g x ∈ V0 := by
          intro x hx
          rcases (hV_mem_iff x).mp hx with ⟨hxlt, hx0, hxg, h1, h2⟩
          refine ⟨hxlt, (hV_mem_iff (tau p g x)).mpr ⟨tau_lt hglt hxlt, ?_, ?_, ?_, ?_⟩⟩
          · intro h0; unfold tau at h0; split at h0 <;> omega
          · intro hg_; unfold tau at hg_; split at hg_ <;> omega
          · have hdiff : (g + p - x) % p = tau p g x := by
              unfold tau; by_cases hle : x ≤ g
              · simp only [hle, ↓reduceIte]; rw [show g + p - x = (g - x) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · simp only [hle, ↓reduceIte]; rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [← hdiff]
            intro hqr
            have hneg : (x + p - g) % p = p - (g + p - x) % p := by
              by_cases hlt : x < g
              · rw [show x + p - g = p - (g - x) by omega, Nat.mod_eq_of_lt (by omega),
                    show g + p - x = (g - x) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · rw [show x + p - g = (x - g) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
                    show g + p - x = p - (x - g) by omega, Nat.mod_eq_of_lt (by omega)]; omega
            rw [hneg] at h2
            exact h2 ((qr_neg_iff hp' hs hss (by rw [hdiff]; unfold tau; split <;> omega) (by rw [hdiff]; exact tau_lt hglt hxlt)).mpr hqr)
          · have hdiff : (tau p g x + p - g) % p = p - x := by
              unfold tau; by_cases hle : x ≤ g
              · simp only [hle, ↓reduceIte]; rw [show g - x + p - g = p - x by omega, Nat.mod_eq_of_lt (by omega)]
              · simp only [hle, ↓reduceIte]; rw [show p + g - x + p - g = (p - x) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hdiff]
            exact fun hqr => h1 ((qr_neg_iff hp' hs hss (by omega) hxlt).mp hqr)
        have hB_sub : ∀ b ∈ B, b ∈ V0 := by
          intro b hb
          have hbg : b ≠ g := ne_of_mem_erase_nodup (List.Nodup.erase 0 hA2.1.1) hb
          have hb1 : b ∈ A2.erase 0 := List.mem_of_mem_erase hb
          have hb0 : b ≠ 0 := ne_of_mem_erase_nodup hA2.1.1 hb1
          have hbA2 : b ∈ A2 := List.mem_of_mem_erase hb1
          have hblt : b < p := hA2.1.2 b hbA2
          have hb_nqr : ¬ IsQR p b := by
            have h1 := hA2.2 b hbA2 0 h0_A2 hb0
            have h2 : (b + p - 0) % p = b := by rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hblt]
            rwa [h2] at h1
          exact (hV_mem_iff b).mpr ⟨hblt, hb0, hbg, hb_nqr, hA2.2 b hbA2 g hg_A2 hbg⟩
        have hB_adj : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true := by
          intro a ha b hb hab
          have haA2 : a ∈ A2 := List.mem_of_mem_erase (List.mem_of_mem_erase ha)
          have hbA2 : b ∈ A2 := List.mem_of_mem_erase (List.mem_of_mem_erase hb)
          exact (adjMask_iff hp' hodd hs hss (hA2.1.2 a haA2) (hA2.1.2 b hbA2) hab).mpr (hA2.2 a haA2 b hbA2 hab)
        have hB_len : B.length + 2 = (a0 :: a1 :: rest').length := by
          have hlen2 : A2.length = (a0 :: a1 :: rest').length := by simp [A2, A1]
          have hg_er : g ∈ A2.erase 0 := (List.mem_erase_of_ne hgne0).mpr hg_A2
          have h1 : (A2.erase 0).length = A2.length - 1 := List.length_erase_of_mem h0_A2
          have h2 : B.length = (A2.erase 0).length - 1 := List.length_erase_of_mem hg_er
          have hpos : 2 ≤ A2.length := by rw [hlen2]; simp
          omega
        by_cases hgt : m - 1 ≤ B.length
        · exfalso
          have hB_ne : B ≠ [] := by intro h; rw [h] at hgt; simp at hgt; omega
          let mins := B.map (fun x => min x (tau p g x))
          have hmins_ne : mins ≠ [] := by intro h; exact hB_ne (List.map_eq_nil_iff.mp h)
          let v := minNatList mins
          have hv_mem_mins : v ∈ mins := minNatList_mem mins hmins_ne
          rcases List.mem_map.mp hv_mem_mins with ⟨b0, hb0B, hb0_eq⟩
          have hb0V : b0 ∈ V0 := hB_sub b0 hb0B
          have hb0_lt : b0 < p := (hV_inv b0 hb0V).1
          have hv_le_all : ∀ b ∈ B, v ≤ b ∧ v ≤ tau p g b := by
            intro b hb
            have hle := minNatList_le mins (min b (tau p g b)) (List.mem_map.mpr ⟨b, hb, rfl⟩)
            exact ⟨Nat.le_trans hle (Nat.min_le_left _ _), Nat.le_trans hle (Nat.min_le_right _ _)⟩
          have hv_in_V : v ∈ V0 := by
            by_cases hle : b0 ≤ tau p g b0
            · have : v = b0 := by rw [← hb0_eq, Nat.min_eq_left hle]
              rw [this]; exact hb0V
            · have : v = tau p g b0 := by rw [← hb0_eq, Nat.min_eq_right (by omega)]
              rw [this]; exact (hV_inv b0 hb0V).2
          have hv_le_tau : v ≤ tau p g v := by
            by_cases hle : b0 ≤ tau p g b0
            · have : v = b0 := by rw [← hb0_eq, Nat.min_eq_left hle]
              rw [this]; exact hle
            · have : v = tau p g b0 := by rw [← hb0_eq, Nat.min_eq_right (by omega)]
              rw [this, tau_invol hglt hb0_lt]; omega
          by_cases hv_end : v < hiEnd
          · obtain ⟨lo, hi, hlo, hhi, hchk⟩ := hChunks v hv_end
            unfold checkChunk at hchk
            rw [List.all_eq_true] at hchk
            have hv_filt : v ∈ V0.filter (fun x => decide (lo ≤ x) && decide (x < hi) && decide (x ≤ tau p g x)) := by
              rw [List.mem_filter]
              exact ⟨hv_in_V, by simp [hlo, hhi, hv_le_tau]⟩
            have hno_v := hchk v hv_filt
            simp only [Bool.not_eq_true'] at hno_v
            have hB_avail : ∀ b ∈ B, b ∈ availFrom p g v V0 := by
              intro b hb
              rw [availFrom, List.mem_filter]
              exact ⟨hB_sub b hb, by simp [(hv_le_all b hb).1, (hv_le_all b hb).2]⟩
            by_cases hvB : v ∈ B
            · have htrue := clique_mem_imp_hasCliqueFast adj (m - 2)
                (((availFrom p g v V0).erase v).filter (fun u => adj v u)) (B.erase v) (hB_nd.erase v)
                (fun b hb => by
                  have hne := ne_of_mem_erase_nodup hB_nd hb
                  have hbB := List.mem_of_mem_erase hb
                  exact List.mem_filter.mpr ⟨(List.mem_erase_of_ne hne).mpr (hB_avail b hbB), hB_adj v hvB b hbB hne.symm⟩)
                (fun a ha b hb hab => hB_adj a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb) hab)
                (by have := List.length_erase_of_mem hvB; omega)
              dsimp only [adj, M0, V0] at htrue
              rw [hno_v] at htrue; cases htrue
            · have htvB : tau p g v ∈ B := by
                by_cases hle : b0 ≤ tau p g b0
                · have : v = b0 := by rw [← hb0_eq, Nat.min_eq_left hle]
                  exact absurd (this ▸ hb0B) hvB
                · have hv_eq : v = tau p g b0 := by rw [← hb0_eq, Nat.min_eq_right (by omega)]
                  rw [hv_eq, tau_invol hglt hb0_lt]; exact hb0B
              let B' := B.map (tau p g)
              have hB'_nd : B'.Nodup := by
                refine nodup_map_of_injOn hB_nd ?_
                intro a ha b hb hab
                rw [← tau_invol hglt (hV_inv a (hB_sub a ha)).1,
                    ← tau_invol hglt (hV_inv b (hB_sub b hb)).1, hab]
              have hB'_avail : ∀ x ∈ B', x ∈ availFrom p g v V0 := by
                intro x hx
                rcases List.mem_map.mp hx with ⟨b, hbB, rfl⟩
                rw [availFrom, List.mem_filter]
                have hblt := (hV_inv b (hB_sub b hbB)).1
                refine ⟨(hV_inv b (hB_sub b hbB)).2, ?_⟩
                rw [tau_invol hglt hblt]
                simp [(hv_le_all b hbB).1, (hv_le_all b hbB).2]
              have hB'_adj : ∀ a ∈ B', ∀ b ∈ B', a ≠ b → adj a b = true := by
                intro a ha b hb hab
                rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
                rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
                have hxy : x ≠ y := fun h => hab (by rw [h])
                dsimp only [adj, M0]
                rw [adjMask_tau hp' hodd hs hss hglt (hV_inv x (hB_sub x hx)).1 (hV_inv y (hB_sub y hy)).1 hxy]
                exact hB_adj x hx y hy hxy
              have hvB' : v ∈ B' :=
                List.mem_map.mpr ⟨tau p g v, htvB, tau_invol hglt (hV_inv v hv_in_V).1⟩
              have htrue := clique_mem_imp_hasCliqueFast adj (m - 2)
                (((availFrom p g v V0).erase v).filter (fun u => adj v u)) (B'.erase v) (hB'_nd.erase v)
                (fun b hb => by
                  have hne := ne_of_mem_erase_nodup hB'_nd hb
                  have hbB' := List.mem_of_mem_erase hb
                  exact List.mem_filter.mpr ⟨(List.mem_erase_of_ne hne).mpr (hB'_avail b hbB'), hB'_adj v hvB' b hbB' hne.symm⟩)
                (fun a ha b hb hab => hB'_adj a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb) hab)
                (by have := List.length_erase_of_mem hvB'; have hlenB' : B'.length = B.length := List.length_map ..; omega)
              dsimp only [adj, M0, V0] at htrue
              rw [hno_v] at htrue; cases htrue
          · unfold checkTail at hTail
            have hB_tail : ∀ b ∈ B, b ∈ availFrom p g hiEnd V0 := by
              intro b hb
              rw [availFrom, List.mem_filter]
              have ⟨h1, h2⟩ := hv_le_all b hb
              exact ⟨hB_sub b hb, by simp [show hiEnd ≤ b by omega, show hiEnd ≤ tau p g b by omega]⟩
            obtain ⟨w, hwP, _⟩ := peelKFast_hits_clique adj (m - 2) (availFrom p g hiEnd V0) B hB_nd hB_tail hB_adj (by omega)
            cases hP : peelKFast adj (m - 2) (availFrom p g hiEnd V0) with
            | nil => rw [hP] at hwP; cases hwP
            | cons _ _ =>
              dsimp only [adj, M0, V0] at hP
              rw [hP] at hTail; cases hTail
        · omega

end Wave9Crown.P05Paley
