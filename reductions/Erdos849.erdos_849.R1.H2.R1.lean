import OMAReductions.R_Erdos849_erdos_849_R1

/-! # Finite exclusion of six equal rows in the binomial triangle -/

namespace OMA.R_Erdos849_erdos_849_R1_H2_R1

open Nat

private def cap : ℕ := 100000000

private def rowStop : ℕ → ℕ
  | 5 => 106
  | 6 => 68
  | 7 => 51
  | 8 => 42
  | 9 => 37
  | 10 => 34
  | 11 => 32
  | 12 => 31
  | 13 => 30
  | 14 => 30
  | _ => 0

private def coeff (p : ℕ × ℕ) : ℕ := p.1.descFactorial p.2 / p.2.factorial

private theorem coeff_eq (p : ℕ × ℕ) : coeff p = p.1.choose p.2 :=
  (Nat.choose_eq_descFactorial_div_factorial _ _).symm

private def highPairs : List (ℕ × ℕ) :=
  (List.range 15).flatMap fun k =>
    ((List.range (rowStop k)).map fun n => (n,k)).filter fun p =>
      decide (5 ≤ p.2 ∧ 2*p.2 ≤ p.1 ∧ coeff p ≤ cap ∧ coeff p ≠ 3003)

private theorem column_mono {n i j : ℕ} (hij : i ≤ j) (hj : 2 * j ≤ n) :
    n.choose i ≤ n.choose j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem large_column_bound {n k : ℕ} (hk : 5 ≤ k) (hkn : 2*k ≤ n)
    (hcap : n.choose k ≤ cap) : k < 15 ∧ n < rowStop k := by
  have small : k < 15 := by
    by_contra! h
    have hlow : (30 : ℕ).choose 15 ≤ n.choose k :=
      (Nat.choose_le_choose 15 (by omega : 30 ≤ n)).trans (column_mono h hkn)
    have h44 : cap < (30 : ℕ).choose 15 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      decide +kernel
    omega
  refine ⟨small, ?_⟩
  have hstop : cap < (rowStop k).choose k := by
    interval_cases k <;>
      rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
  by_contra! h
  have := Nat.choose_le_choose k h
  omega

private def bitCertificate : List ℕ → ℕ × Bool
  | [] => (0, true)
  | x :: xs =>
      let previous := bitCertificate xs
      (previous.1 ||| (1 <<< x), previous.2 && !(previous.1.testBit x))

private theorem bitCertificate_mem {x : ℕ} : ∀ {xs : List ℕ},
    x ∈ xs → (bitCertificate xs).1.testBit x = true
  | [], h => by simp at h
  | a::as, h => by
    rw [List.mem_cons] at h
    simp only [bitCertificate, Nat.testBit_lor]
    rcases h with rfl | h
    · simp [Nat.testBit_shiftLeft]
    · simp [bitCertificate_mem h]

private theorem bitCertificate_distinct : ∀ {xs : List ℕ},
    (bitCertificate xs).2 = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x::xs, h => by
    simp only [bitCertificate, Bool.and_eq_true] at h
    apply List.nodup_cons.mpr
    exact ⟨fun hm => by simpa [bitCertificate_mem hm] using h.2,
      bitCertificate_distinct h.1⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem highValues_distinct : (highPairs.map coeff).Nodup := by
  apply List.Nodup.of_map (fun n : ℕ => n % 5813)
  apply bitCertificate_distinct
  decide +kernel

private theorem mem_highPairs {n k : ℕ} (hk : 5 ≤ k) (hkn : 2*k ≤ n)
    (hcap : n.choose k ≤ cap) (hex : n.choose k ≠ 3003) : (n,k) ∈ highPairs := by
  obtain ⟨hkl, hnl⟩ := large_column_bound hk hkn hcap
  apply List.mem_flatMap.mpr
  refine ⟨k, List.mem_range.mpr hkl, List.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact List.mem_map.mpr ⟨n, List.mem_range.mpr hnl, rfl⟩
  · simpa [coeff_eq] using And.intro hk (And.intro hkn (And.intro hcap hex))

private theorem high_columns_unique {n k n' k' : ℕ} (hk : 5 ≤ k) (hk' : 5 ≤ k')
    (hkn : 2*k ≤ n) (hkn' : 2*k' ≤ n')
    (hcap : n.choose k ≤ cap) (hex : n.choose k ≠ 3003)
    (h : n.choose k = n'.choose k') : n = n' ∧ k = k' := by
  have p := mem_highPairs hk hkn hcap hex
  have q := mem_highPairs hk' hkn' (h ▸ hcap) (h ▸ hex)
  have he := List.inj_on_of_nodup_map highValues_distinct p q (by simpa [coeff_eq] using h)
  exact Prod.mk.inj he


private theorem row_injective {n n' k : ℕ} (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (hn' : 2*k ≤ n') (he : n.choose k = n'.choose k) : n = n' := by
  have strict {x y : ℕ} (hxy : x < y) (hx : 2*k ≤ x) : x.choose k < y.choose k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    apply lt_of_lt_of_le _ (Nat.choose_le_choose _ (by omega : x+1 ≤ y))
    rw [Nat.choose_succ_succ]
    have hpos : 0 < x.choose j := Nat.choose_pos (by omega)
    omega
  rcases lt_trichotomy n n' with h | rfl | h
  · exact ((strict h hn).ne he).elim
  · rfl
  · exact ((strict h hn').ne he.symm).elim

private theorem rows_3003_subset {n k : ℕ} (hk : 1 ≤ k) (hkn : 2*k ≤ n)
    (hv : n.choose k = 3003) : n ∈ ({14,15,78,3003} : Finset ℕ) := by
  by_cases h : k = 1
  · subst k
    simp at hv
    simp [hv]
  have hk2 : 2 ≤ k := by omega
  have hkl : k < 7 := by
    by_contra! hg
    have hl := (Nat.choose_le_choose 7 (by omega : 14 ≤ n)).trans (column_mono hg hkn)
    have h14 : 3003 < (14 : ℕ).choose 7 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
    omega
  have hnl : n < 79 := by
    by_contra! hg
    have hl := (Nat.choose_le_choose 2 hg).trans (column_mono hk2 hkn)
    have h79 : 3003 < (79 : ℕ).choose 2 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
    omega
  have check : ∀ (i : Fin 79) (j : Fin 7), 2 ≤ j.val → 2*j.val ≤ i.val →
      coeff (i.val,j.val) = 3003 → i.val ∈ ({14,15,78,3003} : Finset ℕ) := by
    decide +kernel
  exact check ⟨n, hnl⟩ ⟨k, hkl⟩ hk2 hkn (by simpa [coeff_eq] using hv)

private theorem witnessed_rows_le_five {a : ℕ} {s : Finset ℕ} (ha : a ≤ cap)
    (hs : ∀ n ∈ s, ∃ k ≥ 1, 2*k ≤ n ∧ n.choose k = a) : s.card ≤ 5 := by
  classical
  by_cases h3003 : a = 3003
  · have hsub : s ⊆ ({14,15,78,3003} : Finset ℕ) := by
      intro n hn
      obtain ⟨k,h1,h2,h3⟩ := hs n hn
      exact rows_3003_subset h1 h2 (h3.trans h3003)
    exact (Finset.card_le_card hsub).trans (by decide)
  let k (n : ℕ) : ℕ := if h : n ∈ s then (hs n h).choose else 1
  have hk (n : ℕ) (hn : n ∈ s) : 1 ≤ k n ∧ 2*k n ≤ n ∧ n.choose (k n) = a := by
    simpa [k, hn] using (hs n hn).choose_spec
  have hi : s.card ≤ (Finset.Icc 1 5).card := by
    apply Finset.card_le_card_of_injOn (fun n => min (k n) 5)
    · intro n hn
      have h1 := (hk n hn).1
      exact Finset.mem_Icc.mpr ⟨le_min h1 (by decide), min_le_right _ _⟩
    · intro n hn n' hn' he
      change min (k n) 5 = min (k n') 5 at he
      rcases hk n hn with ⟨h1,h2,h3⟩
      rcases hk n' hn' with ⟨h1',h2',h3'⟩
      by_cases hsmall : k n < 5
      · have heq : k n = k n' := by omega
        rw [← heq] at h2' h3'
        exact row_injective h1 h2 h2' (h3.trans h3'.symm)
      · have h5 : 5 ≤ k n := by omega
        have h5' : 5 ≤ k n' := by omega
        exact (high_columns_unique h5 h5' h2 h2' (h3 ▸ ha) (h3 ▸ h3003)
          (h3.trans h3'.symm)).1
  exact hi.trans (by decide)


/-- Witnessed rows containing the chosen coefficient on or left of the middle. -/
private def witnesses (a : ℕ) (s : Finset ℕ) : Prop :=
  ∀ n ∈ s, ∃ k ≥ 1, 2*k ≤ n ∧ n.choose k = a

/-- Above the verified cutoff, six rows imply an earlier coefficient with five rows. -/
def H1 : Prop := ∀ (a : ℕ) (s : Finset ℕ), 100000000 < a → 5 < s.card →
  witnesses a s → ∃ (b : ℕ) (u : Finset ℕ), b < a ∧ 5 ≤ u.card ∧ witnesses b u

/-- Above the verified cutoff, descend from at least seven rows at any larger threshold. -/
def H2 : Prop := ∀ (t a : ℕ) (s : Finset ℕ), 6 ≤ t → 100000000 < a → t < s.card →
  witnesses a s → ∃ (b : ℕ) (u : Finset ℕ), b < a ∧ t ≤ u.card ∧ witnesses b u

theorem main : H1 → H2 → OMA.R_Erdos849_erdos_849_R1.H2 := by
  intro hfive hmany t a s ht hts hrows
  have ha : cap < a := by
    by_contra! hb
    have hsmall := witnessed_rows_le_five hb hrows
    omega
  by_cases h : t = 5
  · subst t
    exact hfive a s ha hts hrows
  · exact hmany t a s (by omega) ha hts hrows

end OMA.R_Erdos849_erdos_849_R1_H2_R1
