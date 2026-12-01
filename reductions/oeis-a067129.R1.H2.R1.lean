import OMAReductions.R_oeis_a067129_R1
import Mathlib

/-!
# Distinct prime factors of the neighbors in A067129

An even term with center divisible by three needs a neighbor with at
least four distinct prime factors. Otherwise it needs a neighbor with
at least five. Ordered Euler factors and the divisor sums of twice the
center yield the bounds and the corresponding lower bounds on the center.
-/

namespace OMA.R_oeis_a067129_R1_H2_R1

open OMA.S_oeis_a067129 (sigma IsTerm)
open Finset

private theorem sigma_euler_bound {n : ℕ} (hn : n ≠ 0) :
    (sigma n : ℚ) ≤ (∏ p ∈ n.primeFactors, (p : ℚ) / (p-1)) * n := by
  have hs : sigma n = ∏ p ∈ n.primeFactors, ∑ j ∈ range (n.factorization p+1), p^j :=
    Nat.sum_divisors hn
  have hn' := Nat.prod_primeFactors_pow_factorization hn
  rw [hs, Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, ((p : ℚ) / (p-1)) * ((p ^ n.factorization p : ℕ) : ℚ) := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) ?_
      intro p hp
      have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
      have hep : p-1+1=p := by omega
      have he := geom_sum_mul_add (p-1) (n.factorization p+1)
      rw [hep, pow_succ] at he
      have hle : (∑ i ∈ range (n.factorization p+1), p^i) * (p-1) ≤ p^n.factorization p * p := by
        omega
      have hle' := (show ((∑ i ∈ range (n.factorization p+1), p^i : ℕ) : ℚ) *
          ((p-1:ℕ):ℚ) ≤ ((p^n.factorization p : ℕ):ℚ) * p by
        exact_mod_cast hle)
      rw [Nat.cast_sub hp1.le] at hle'
      norm_num only [Nat.cast_one] at hle'
      have hpos : 0 < (p:ℚ)-1 := sub_pos.mpr (by exact_mod_cast hp1)
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      simpa only [mul_comm] using hle'
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Nat.cast_prod, ← hn']

private theorem ordered_ge_of_count (s : Finset ℕ) {m : ℕ} (he : s.card=m)
    (i : Fin m) (t : ℕ) (allowed : ℕ → Prop) [DecidablePred allowed]
    (hall : ∀ x ∈ s, allowed x)
    (hc : ((range t).filter allowed).card ≤ i.val) :
    t ≤ s.orderEmbOfFin he i := by
  let e := s.orderEmbOfFin he
  by_contra! h
  have hi : i.val+1 ≤ m := i.isLt
  have hsub : (Finset.univ : Finset (Fin (i.val+1))).map
      ((Fin.castLEEmb hi).trans e.toEmbedding) ⊆
      (range t).filter allowed := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
    change e (Fin.castLE hi j) ∈ _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ((e.monotone ?_).trans_lt h), ?_⟩
    · exact show j.val ≤ i.val by omega
    · exact hall _ (s.orderEmbOfFin_mem he _)
  have hle := Finset.card_le_card hsub
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
  omega

private theorem ratio_anti {a p : ℕ} (ha : 1 < a) (hap : a ≤ p) :
    (p:ℚ)/(p-1) ≤ (a:ℚ)/(a-1) := by
  have ha' : (1:ℚ) < a := by exact_mod_cast ha
  have hp' : (1:ℚ) < p := by exact_mod_cast ha.trans_le hap
  have hap' : (a:ℚ) ≤ p := by exact_mod_cast hap
  apply (div_le_div_iff₀ (by linarith : 0 < (p:ℚ)-1) (by linarith : 0 < (a:ℚ)-1)).mpr
  nlinarith only [hap']

private def primeThreshold (excludeThree : Bool) (i : ℕ) : ℕ :=
  if excludeThree then [5,7,11,13,17][i]! else [3,5,7,11][i]!

private theorem primeThreshold_data (excludeThree : Bool) (i : ℕ)
    (hi : i < if excludeThree then 5 else 4) :
    1 < primeThreshold excludeThree i ∧
    ((range (primeThreshold excludeThree i)).filter
      (fun p => p.Prime ∧ (if excludeThree then 5 else 3) ≤ p)).card ≤ i := by
  cases excludeThree <;> simp at hi
  all_goals interval_cases i <;> decide

private def thresholdRatio (excludeThree : Bool) (i : ℕ) : ℚ :=
  let a := primeThreshold excludeThree i
  (a:ℚ)/(a-1)

private theorem threshold_prod_bound (excludeThree : Bool) (m : ℕ)
    (hm : m ≤ if excludeThree then 4 else 3) :
    (∏ i ∈ range m, thresholdRatio excludeThree i) ≤
      (if excludeThree then (7/4:ℚ) else 35/16) := by
  cases excludeThree <;> simp at hm
  all_goals interval_cases m <;> norm_num [Finset.prod_range_succ, thresholdRatio, primeThreshold]

/-- Ordered Euler factors give a uniform bound when the prime support is small. -/
theorem sigma_small_support {n : ℕ} (hn : n ≠ 0) (excludeThree : Bool)
    (hs : ∀ p ∈ n.primeFactors, (if excludeThree then 5 else 3) ≤ p)
    (hc : n.primeFactors.card ≤ if excludeThree then 4 else 3) :
    (sigma n : ℚ) ≤ (if excludeThree then 7/4 else 35/16) * n := by
  let s := n.primeFactors
  let m := s.card
  let e := s.orderEmbOfFin (rfl : s.card=m)
  have hmc : m ≤ if excludeThree then 4 else 3 := hc
  have hlarge : m ≤ if excludeThree then 5 else 4 := by cases excludeThree <;> simpa using Nat.le_succ_of_le hmc
  have hlo (i : Fin m) : primeThreshold excludeThree i.val ≤ e i := by
    have hdata := primeThreshold_data excludeThree i.val (i.isLt.trans_le hlarge)
    exact ordered_ge_of_count s rfl i (primeThreshold excludeThree i.val)
      (fun p => p.Prime ∧ (if excludeThree then 5 else 3) ≤ p)
      (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,hs p hp⟩) hdata.2
  let f := thresholdRatio excludeThree
  have hprod : (∏ p ∈ s, (p:ℚ)/(p-1)) ≤ ∏ i ∈ range m, f i := by
    have he : (Finset.univ : Finset (Fin m)).map e.toEmbedding = s := by
      rw [Finset.map_eq_image]
      exact s.image_orderEmbOfFin_univ rfl
    rw [← he, Finset.prod_map, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_le_prod (fun i _ => by
      have hp := (Nat.prime_of_mem_primeFactors (s.orderEmbOfFin_mem rfl i)).one_lt
      have hp' : (1:ℚ) < e i := by exact_mod_cast hp
      change 0 ≤ (e i : ℚ) / ((e i : ℚ) - 1)
      exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)) ?_
    intro i _
    exact ratio_anti (primeThreshold_data excludeThree i.val (i.isLt.trans_le hlarge)).1 (hlo i)
  exact (sigma_euler_bound hn).trans
    (mul_le_mul_of_nonneg_right (hprod.trans (threshold_prod_bound excludeThree m hmc))
      (by positivity))


private theorem even_center_sigma_lower {k : ℕ} (hk : 6 ≤ k) (he : Even k) :
    7*k+6 ≤ 2*sigma (2*k) := by
  obtain ⟨j,hj⟩ := he
  have heq : k=2*j := by omega
  subst k
  have hj3 : 3 ≤ j := by omega
  have hs : ({1, 2, j, 2*j, 4*j} : Finset ℕ) ⊆ (2*(j+j)).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    have hz : 2*(j+j) ≠ 0 := by omega
    refine Nat.mem_divisors.mpr ⟨?_,hz⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact ⟨j+j,rfl⟩
    · exact ⟨4,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
  have h := Finset.sum_le_sum_of_subset hs (f:=id)
  change (∑ d ∈ ({1, 2, j, 2*j, 4*j} : Finset ℕ), d) ≤ sigma (2*(j+j)) at h
  simp [show 1 ≠ j by omega, show 1 ≠ 2*j by omega, show 1 ≠ 4*j by omega,
    show 2 ≠ j by omega, show 2 ≠ 2*j by omega, show 2 ≠ 4*j by omega,
    show j ≠ 2*j by omega, show j ≠ 4*j by omega, show 2*j ≠ 4*j by omega] at h
  omega

private theorem six_center_sigma_lower {k : ℕ} (hk : 6 ≤ k) (h6 : 6 ∣ k) :
    14*k ≤ 3*sigma (2*k) := by
  obtain ⟨j,rfl⟩ := h6
  have hj : 0 < j := by omega
  have hs : ({j, 2*j, 3*j, 4*j, 6*j, 12*j} : Finset ℕ) ⊆ (2*(6*j)).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    have hz : 2*(6*j) ≠ 0 := by omega
    refine Nat.mem_divisors.mpr ⟨?_,hz⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨12,by omega⟩
    · exact ⟨6,by omega⟩
    · exact ⟨4,by omega⟩
    · exact ⟨3,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
  have h := Finset.sum_le_sum_of_subset hs (f:=id)
  change (∑ d ∈ ({j, 2*j, 3*j, 4*j, 6*j, 12*j} : Finset ℕ), d) ≤ sigma (2*(6*j)) at h
  have hne (a b : ℕ) (hab : a ≠ b) : a*j ≠ b*j := fun he => hab (Nat.eq_of_mul_eq_mul_right hj he)
  simp [show j ≠ 2*j by omega, show j ≠ 3*j by omega, show j ≠ 4*j by omega,
    show j ≠ 6*j by omega, show j ≠ 12*j by omega, hne 2 3 (by decide), hne 2 4 (by decide),
    hne 2 6 (by decide), hne 2 12 (by decide), hne 3 4 (by decide), hne 3 6 (by decide),
    hne 3 12 (by decide), hne 4 6 (by decide), hne 4 12 (by decide), hne 6 12 (by decide)] at h
  omega

private theorem oddNeighbors {k n : ℕ} (hk : 6 ≤ k) (he : Even k) (hn : n=k-3 ∨ n=k+3) : ¬ 2 ∣ n := by
  rw [even_iff_two_dvd] at he
  obtain ⟨j,hj⟩ := he
  intro hn2
  obtain ⟨i,hi⟩ := hn2
  rcases hn with h|h <;> omega

private theorem neighbor_prime_ge_three {k n : ℕ} (hk : 6 ≤ k) (he : Even k) (hn : n=k-3 ∨ n=k+3) (p : ℕ) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h2 := hpp.two_le
  by_contra! h
  have he' : p=2 := by omega
  exact oddNeighbors hk he hn (he' ▸ Nat.dvd_of_mem_primeFactors hp)

private theorem neighbor_prime_ge_five {k n : ℕ} (hk : 6 ≤ k) (he : Even k) (hn : n=k-3 ∨ n=k+3) (h3 : ¬ 3 ∣ k)
      (p : ℕ) (hp : p ∈ n.primeFactors) : 5 ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hb := neighbor_prime_ge_three hk he hn p hp
  by_contra! h
  rcases (by omega : p=3 ∨ p=4) with rfl|rfl
  · have hdiv := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨i,hi⟩ := hdiv
    rcases hn with hne|hne
    · exact h3 ⟨i+1,by omega⟩
    · exact h3 ⟨i-1,by omega⟩
  · norm_num at hpp

theorem even_term_prime_count {k : ℕ} (hk : 6 ≤ k) (he : Even k) (ht : IsTerm k) :
    (3 ∣ k → 3 < (k-3).primeFactors.card ∨ 3 < (k+3).primeFactors.card) ∧
    (¬ 3 ∣ k → 4 < (k-3).primeFactors.card ∨ 4 < (k+3).primeFactors.card) := by
  have hsum := ht.2
  have hsum' : (sigma (k-3) : ℚ) + sigma (k+3) = sigma (2*k) := by exact_mod_cast hsum
  constructor
  · intro h3
    have h6 : 6 ∣ k := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp he) h3
    by_contra! h
    have hl := sigma_small_support (n:=k-3) (by omega) false (neighbor_prime_ge_three hk he (Or.inl rfl)) h.1
    have hr := sigma_small_support (n:=k+3) (by omega) false (neighbor_prime_ge_three hk he (Or.inr rfl)) h.2
    have hlower : (14:ℚ)*k ≤ 3*sigma (2*k) := by exact_mod_cast six_center_sigma_lower hk h6
    have hsub : ((k-3:ℕ):ℚ) = (k:ℚ)-3 := by rw [Nat.cast_sub (by omega)]; norm_num
    simp only [Bool.false_eq_true, if_false, hsub, Nat.cast_add, Nat.cast_ofNat] at hl hr
    -- The Euler bound is actually 35/16 in this case, strictly below 7/3.
    linarith
  · intro h3
    by_contra! h
    have hl := sigma_small_support (n:=k-3) (by omega) true (neighbor_prime_ge_five hk he (Or.inl rfl) h3) h.1
    have hr := sigma_small_support (n:=k+3) (by omega) true (neighbor_prime_ge_five hk he (Or.inr rfl) h3) h.2
    have hlower : (7:ℚ)*k+6 ≤ 2*sigma (2*k) := by exact_mod_cast even_center_sigma_lower hk he
    have hsub : ((k-3:ℕ):ℚ) = (k:ℚ)-3 := by rw [Nat.cast_sub (by omega)]; norm_num
    simp only [if_true, hsub, Nat.cast_add, Nat.cast_ofNat] at hl hr
    linarith


/-- Enough distinct admissible primes impose a lower bound on the number itself. -/
theorem size_of_large_support {n : ℕ} (hn : 0 < n) (excludeThree : Bool)
    (hs : ∀ p ∈ n.primeFactors, (if excludeThree then 5 else 3) ≤ p)
    (hc : (if excludeThree then 5 else 4) ≤ n.primeFactors.card) :
    (if excludeThree then 85085 else 1155) ≤ n := by
  let s := n.primeFactors
  let m : ℕ := if excludeThree then 5 else 4
  let e := s.orderEmbOfFin (rfl : s.card = s.card)
  let f : Fin m ↪ ℕ := (Fin.castLEEmb hc).trans e.toEmbedding
  have hsubset : (Finset.univ : Finset (Fin m)).map f ⊆ s := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact s.orderEmbOfFin_mem rfl (Fin.castLE hc i)
  have hconst : (∏ i : Fin m, primeThreshold excludeThree i.val) =
      (if excludeThree then 85085 else 1155) := by
    rw [Fin.prod_univ_eq_prod_range]
    cases excludeThree <;> norm_num [m, Finset.prod_range_succ, primeThreshold]
  have hle : (∏ i : Fin m, primeThreshold excludeThree i.val) ≤ ∏ i : Fin m, f i := by
    refine Finset.prod_le_prod' fun i _ => ?_
    have hi : i.val < m := i.isLt
    exact ordered_ge_of_count s rfl (Fin.castLE hc i) (primeThreshold excludeThree i.val)
      (fun p => p.Prime ∧ (if excludeThree then 5 else 3) ≤ p)
      (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,hs p hp⟩)
      (primeThreshold_data excludeThree i.val hi).2
  rw [hconst] at hle
  have hprod : (∏ p ∈ (Finset.univ : Finset (Fin m)).map f, p) = ∏ i : Fin m, f i := by
    simpa only [id_eq] using Finset.prod_map (Finset.univ : Finset (Fin m)) f id
  have hdvd : (∏ p ∈ (Finset.univ : Finset (Fin m)).map f, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsubset).trans (Nat.prod_primeFactors_dvd n)
  rw [hprod] at hdvd
  exact hle.trans (Nat.le_of_dvd hn hdvd)


theorem even_term_minimum {k : ℕ} (hk : 6 ≤ k) (he : Even k) (ht : IsTerm k) :
    (3 ∣ k → 1152 ≤ k) ∧ (¬ 3 ∣ k → 85082 ≤ k) := by
  obtain ⟨ha,hb⟩ := even_term_prime_count hk he ht
  constructor
  · intro h3
    rcases ha h3 with hl|hr
    · have hm := size_of_large_support (n:=k-3) (by omega) false
        (neighbor_prime_ge_three hk he (Or.inl rfl)) hl
      change 1155 ≤ k-3 at hm
      omega
    · have hm := size_of_large_support (n:=k+3) (by omega) false
        (neighbor_prime_ge_three hk he (Or.inr rfl)) hr
      change 1155 ≤ k+3 at hm
      omega
  · intro h3
    rcases hb h3 with hl|hr
    · have hm := size_of_large_support (n:=k-3) (by omega) true
        (neighbor_prime_ge_five hk he (Or.inl rfl) h3) hl
      change 85085 ≤ k-3 at hm
      omega
    · have hm := size_of_large_support (n:=k+3) (by omega) true
        (neighbor_prime_ge_five hk he (Or.inr rfl) h3) hr
      change 85085 ≤ k+3 at hm
      omega


/-- An even center divisible by three retains only the case of at least four factors. -/
def H1 : Prop := ∀ k : ℕ, Even k → (∀ m : ℕ, k ≠ m^2 ∧ k ≠ 2*m^2) →
    3 ∣ k → 1152 ≤ k → (3 < (k-3).primeFactors.card ∨ 3 < (k+3).primeFactors.card) →
    ¬ IsTerm k

/-- An even center coprime to three retains only the case of at least five factors. -/
def H2 : Prop := ∀ k : ℕ, Even k → (∀ m : ℕ, k ≠ m^2 ∧ k ≠ 2*m^2) →
    ¬ 3 ∣ k → 85082 ≤ k → (4 < (k-3).primeFactors.card ∨ 4 < (k+3).primeFactors.card) →
    ¬ IsTerm k

theorem main : H1 → H2 → OMA.R_oeis_a067129_R1.H2 := by
  intro h1 h2 k he hs ht
  have hk : 6 ≤ k := by
    have hk4 := ht.1
    have hne : k ≠ 4 := by simpa using (hs 2).1
    obtain ⟨j,hj⟩ := he
    omega
  obtain ⟨count3,count5⟩ := even_term_prime_count hk he ht
  obtain ⟨min3,min5⟩ := even_term_minimum hk he ht
  by_cases h : 3 ∣ k
  · exact h1 k he hs h (min3 h) (count3 h) ht
  · exact h2 k he hs h (min5 h) (count5 h) ht

end OMA.R_oeis_a067129_R1_H2_R1
