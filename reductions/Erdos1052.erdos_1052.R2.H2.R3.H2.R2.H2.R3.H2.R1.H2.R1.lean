import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R1
import Mathlib

/-!
Modulo three, two successive prime shifts force the outer binary exponent
to be odd, unless the last prime is 3. The balance equation gives each
simple prime at most one supplier, so at most one starting vertex ends at
3 after two shifts. The remaining two cases split by the last prime
modulo three.

The supplier bound adapts the square-divisibility argument of @DPS0340
in the merged sibling reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R1_H2_R1

open Finset

private theorem parent_mod_three {p r v : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp3 : 3 < p) (hr3 : 3 < r) (h : 2 ^ v * r = 1 + p) : p % 3 = 1 := by
  have hthree : Nat.Prime 3 := by decide
  have hnp : ¬ 3 ∣ p := fun hd =>
    (ne_of_gt hp3) ((hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd)
  have hnr : ¬ 3 ∣ r := fun hd =>
    (ne_of_gt hr3) ((hr.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd)
  have hns : ¬ 3 ∣ 1 + p := by
    rw [← h]
    intro hd
    rcases hthree.dvd_mul.mp hd with h2 | hrd
    · exact (by decide : ¬ 3 ∣ 2) (hthree.dvd_of_dvd_pow h2)
    · exact hnr hrd
  simp only [Nat.dvd_iff_mod_eq_zero] at hnp hns
  omega

private theorem odd_outer_shift {p r s v w : ℕ} (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 < p) (hr3 : 3 < r) (hs3 : 3 < s)
    (h : 2 ^ v * r = 1 + p) (h' : 2 ^ w * s = 1 + r) : Odd v := by
  have hpmod := parent_mod_three hp hr hp3 hr3 h
  have hrmod := parent_mod_three hr hs hr3 hs3 h'
  rcases Nat.even_or_odd v with he | ho
  · obtain ⟨j, hj⟩ := he
    have hpw : Nat.ModEq 3 (2 ^ v) 1 := by
      rw [hj, ← two_mul, pow_mul]
      simpa using (show Nat.ModEq 3 (2 ^ 2) 1 by decide).pow j
    have hmod := hpw.mul_right r
    rw [h, one_mul] at hmod
    change (1+p) % 3 = r % 3 at hmod
    omega
  · exact ho

private theorem factorization_prime_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun p hp => (hS p hp).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by rw [(hS p hp).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private theorem unique_supplier {b u : ℕ} {S : Finset ℕ} (hb : b ≠ 0)
    (lo : ∀ x ∈ S, 3 ≤ x) (prime : ∀ x ∈ S, x.Prime ∧ ¬ x ∣ b)
    (balance : u * (∏ x ∈ S, (1+x)) = (2*b) * (∏ x ∈ S, x))
    {r q p : ℕ} (hr : r ∈ S) (hq : q ∈ S) (hp : p ∈ S)
    (hqdiv : r ∣ 1+q) (hpdiv : r ∣ 1+p) : q = p := by
  by_contra hne
  have pr := (prime r hr).1
  have nodvd : ¬ r ∣ 2*b := by
    intro hd
    rcases pr.dvd_mul.mp hd with ht | hdiv
    · have := Nat.le_of_dvd (by decide : 0 < 2) ht
      have := lo r hr
      omega
    · exact (prime r hr).2 hdiv
  have hpair : ({q,p} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff, hq, hp]
  have hsq : r ^ 2 ∣ ∏ x ∈ ({q,p} : Finset ℕ), (1+x) := by
    rw [Finset.prod_pair hne, sq]
    exact Nat.mul_dvd_mul hqdiv hpdiv
  have hdiv : r ^ 2 ∣ (2*b) * (∏ x ∈ S, x) := by
    rw [← balance]
    exact (hsq.trans (Finset.prod_dvd_prod_of_subset _ _ _ hpair)).trans (dvd_mul_left _ _)
  have hs0 : (∏ x ∈ S, x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun x hx => (prime x hx).1.ne_zero)
  have hb0 : 2*b ≠ 0 := mul_ne_zero (by decide) hb
  have hval := (pr.pow_dvd_iff_le_factorization (mul_ne_zero hb0 hs0)).mp hdiv
  rw [Nat.factorization_mul hb0 hs0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nodvd, factorization_prime_prod
      (fun x hx => (prime x hx).1), if_pos hr] at hval
  omega

private theorem binary_shift (q : ℕ) :
    2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q :=
  Nat.ordProj_mul_ordCompl_eq_self _ _

/-- Remaining odd shifts, with last prime congruent to 1 modulo three. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1+q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1+q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2 ∧
        Odd ((1+q).factorization 2) ∧ d (d q) % 3 = 1)).card ≤ K

/-- Remaining odd shifts, with last prime congruent to 2 modulo three. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1+q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1+q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2 ∧
        Odd ((1+q).factorization 2) ∧ d (d q) % 3 = 2)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2 c hc hpower
  obtain ⟨K1, hK1⟩ := h1 c hc hpower
  obtain ⟨K2, hK2⟩ := h2 c hc hpower
  refine ⟨K1 + K2 + 1, ?_⟩
  intro a S b u d E ha hsize hinter hsupport hbalance
  let X := E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2 ∧
    Odd ((1+q).factorization 2) ∧ d (d q) % 3 = 1)
  let Y := E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2 ∧
    Odd ((1+q).factorization 2) ∧ d (d q) % 3 = 2)
  let Z := E.filter (fun q => d q ∈ E ∧ d (d q) = 3)
  have hlo (q) (hq : q ∈ S) : 3 ≤ q := (Finset.mem_Icc.mp (hinter hq)).1
  have h01 : X.card ≤ K1 := hK1 a S ha hsize hinter hsupport hbalance
  have h02 : Y.card ≤ K2 := hK2 a S ha hsize hinter hsupport hbalance
  have h03 : Z.card ≤ 1 := Finset.card_le_one.mpr (by
    intro p hp q hq
    obtain ⟨hpE, hdpE, hdp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqE, hdqE, hdq⟩ := Finset.mem_filter.mp hq
    have hds (t) : d t ∣ 1+t := Nat.ordCompl_dvd _ _
    have hdS : d (d p) ∈ S := (Finset.mem_filter.mp hdpE).2.1
    have hbn : b ≠ 0 := by dsimp [b]; exact mul_ne_zero (by positivity) hc.pos.ne'
    have hmid := unique_supplier hbn hlo hsupport hbalance hdS
      (Finset.mem_filter.mp hdpE).1 (Finset.mem_filter.mp hdqE).1
      (hds (d p)) ((hdp.trans hdq.symm).symm ▸ hds (d q))
    exact unique_supplier hbn hlo hsupport hbalance (Finset.mem_filter.mp hdpE).1
      (Finset.mem_filter.mp hpE).1 (Finset.mem_filter.mp hqE).1
      (hds p) (hmid.symm ▸ hds q))
  have hsub :
      E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2 ∧
        1 ≤ (1 + q).factorization 2 % 5 ∧ (1 + q).factorization 2 % 5 ≤ 4 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * d q) % 31 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 3) * d q) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 10) * d q) % 11 ≠ 1) ⊆ X ∪ Y ∪ Z := by
    intro q hq
    obtain ⟨hqE, hdE, hnd, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, _, hq32⟩ := Finset.mem_filter.mp hqE
    obtain ⟨hdS, hddS, hd32⟩ := Finset.mem_filter.mp hdE
    by_cases hthree : d (d q) = 3
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hqE, hdE, hthree⟩))
    have hq32' := Nat.le_of_dvd (by omega : 0 < 1 + q) hq32
    have hd32' := Nat.le_of_dvd (by omega : 0 < 1 + d q) hd32
    have hlast := (hsupport _ hddS).1
    have hlower := hlo _ hddS
    have ho := odd_outer_shift (hsupport _ hqS).1 (hsupport _ hdS).1 hlast
      (by omega) (by omega) (by omega) (binary_shift q) (binary_shift (d q))
    have hmod : d (d q) % 3 ≠ 0 := by
      intro h
      exact hthree ((hlast.dvd_iff_eq (by decide : 3 ≠ 1)).mp
        (Nat.dvd_iff_mod_eq_zero.mpr h))
    by_cases hone : d (d q) % 3 = 1
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hqE, hdE, hnd, ho, hone⟩))))
    · have htwo : d (d q) % 3 = 2 := by omega
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hqE, hdE, hnd, ho, htwo⟩))))
  have hXY := Finset.card_union_le X Y
  have hXYZ := Finset.card_union_le (X ∪ Y) Z
  have hs := Finset.card_le_card hsub
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R1_H2_R1
