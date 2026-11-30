import OMAReductions.R_mse_4887134_R1_H2_R1
import Mathlib

/-!
Additional periodic exclusions for even exponents. Each row records a
divisor of the tested number, the exact order of 2 at that divisor, and
a factor of the order that cannot divide the Fermat exponent.

The period argument adapts the parent reduction. The table records
additional even-exponent classes beyond the published R2 list.
-/

namespace OMA.R_mse_4887134_R1_H2_R1_H2_R1

private structure Exclusion where
  modulus : ℕ
  period : ℕ
  residue : ℕ
  obstruction : ℕ

private def exclusions : List Exclusion := [
  ⟨439, 73, 10, 73⟩,
  ⟨307, 102, 60, 17⟩,
  ⟨937, 117, 73, 13⟩,
  ⟨727, 121, 20, 11⟩,
  ⟨271, 135, 72, 5⟩,
  ⟨139, 138, 28, 23⟩,
  ⟨919, 153, 133, 17⟩,
  ⟨313, 156, 22, 13⟩,
  ⟨163, 162, 142, 9⟩,
  ⟨499, 166, 98, 83⟩,
  ⟨181, 180, 34, 5⟩,
  ⟨367, 183, 48, 61⟩,
  ⟨211, 210, 62, 5⟩,
  ⟨643, 214, 146, 107⟩,
  ⟨463, 231, 197, 7⟩,
  ⟨1399, 233, 27, 233⟩,
  ⟨487, 243, 146, 9⟩,
  ⟨607, 303, 124, 101⟩]

private def certified (e : Exclusion) : Prop :=
  0 < e.period ∧ (2 : ZMod e.modulus) ^ e.period = 1 ∧
  (∀ j : Fin e.period, 0 < j.val → (2 : ZMod e.modulus) ^ j.val ≠ 1) ∧
  3 * (2 : ZMod e.modulus) ^ e.residue + 1 = 0 ∧ e.obstruction ∣ e.period ∧
  (e.obstruction = 9 ∨
    (e.obstruction.Prime ∧ e.obstruction ≠ 2 ∧ e.obstruction ≠ 3))

private instance (e : Exclusion) : Decidable (certified e) := by
  unfold certified
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_checked : ∀ i : Fin exclusions.length, certified exclusions[i.val] := by
  decide +kernel

private theorem not_dvd_test_exponent (s k : ℕ)
    (hs : s = 9 ∨ (s.Prime ∧ s ≠ 2 ∧ s ≠ 3)) : ¬ s ∣ 3 * 2^k := by
  intro h
  rcases hs with rfl | ⟨hp, hp2, hp3⟩
  · have h' : 3 * 3 ∣ 3 * 2^k := h
    have h3 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp h'
    exact (by decide : ¬ 3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3)
  · rcases hp.dvd_mul.mp h with h3 | h2
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3)
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))

private theorem avoids_table {k : ℕ} (h : Nat.ModEq (3*2^k+1) (2^(3*2^k)) 1) :
    ∀ e ∈ exclusions, k % e.period ≠ e.residue := by
  intro e he hr
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp he
  have hc : certified e := hi ▸ table_checked i
  obtain ⟨hdpos, hone, hminimal, hroot, hdiv, hbad⟩ := hc
  have ho : orderOf (2 : ZMod e.modulus) = e.period :=
    (orderOf_eq_iff hdpos).mpr ⟨hone, fun j hj hj0 => hminimal ⟨j, hj⟩ hj0⟩
  have hpow := pow_mod_orderOf (2 : ZMod e.modulus) k
  rw [ho, hr] at hpow
  have hz : ((3*2^k+1 : ℕ) : ZMod e.modulus) = 0 := by
    push_cast
    rw [← hpow]
    exact hroot
  have hmod := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hh := (ZMod.natCast_eq_natCast_iff (2^(3*2^k)) 1 e.modulus).mpr (h.of_dvd hmod)
  push_cast at hh
  exact not_dvd_test_exponent e.obstruction k hbad
    (hdiv.trans (ho ▸ orderOf_dvd_iff_pow_eq_one.mpr hh))

/-- The remaining even exponents divisible by three. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → k % 2 = 0 → k % 18 ≠ 14 → k % 36 ≠ 28 →
  (∀ e ∈ exclusions, k % e.period ≠ e.residue) → k % 3 = 0 →
  Nat.ModEq (3*2^k+1) (2^(3*2^k)) 1 → (3*2^k+1).Prime

/-- The remaining even exponents in the other two classes modulo three. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → k % 2 = 0 → k % 18 ≠ 14 → k % 36 ≠ 28 →
  (∀ e ∈ exclusions, k % e.period ≠ e.residue) → k % 3 ≠ 0 →
  Nat.ModEq (3*2^k+1) (2^(3*2^k)) 1 → (3*2^k+1).Prime

theorem main : H1 → H2 → OMA.R_mse_4887134_R1_H2_R1.H2 := by
  intro h1 h2 k hk he h18 h36 h
  by_cases h3 : k % 3 = 0
  · exact h1 k hk he h18 h36 (avoids_table h) h3 h
  · exact h2 k hk he h18 h36 (avoids_table h) h3 h

end OMA.R_mse_4887134_R1_H2_R1_H2_R1
