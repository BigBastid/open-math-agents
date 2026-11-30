import OMAReductions.R_Erdos87_erdos_87_parts_i_R1
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1

open SimpleGraph Finset

private theorem minimal_chromatic_core {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hG : G.chromaticNumber = (k : ℕ∞)) :
    ∃ S : Finset V, (G.induce (S : Set V)).chromaticNumber = (k : ℕ∞) ∧
      ∀ T : Finset V, T ⊂ S → (G.induce (T : Set V)).chromaticNumber < (k : ℕ∞) := by
  classical
  let P (n : ℕ) : Prop := ∃ S : Finset V, S.card=n ∧
    (G.induce (S : Set V)).chromaticNumber=(k : ℕ∞)
  have hP : ∃ n, P n := by
    refine ⟨Fintype.card V, Finset.univ, by simp, ?_⟩
    rw [Finset.coe_univ, chromaticNumber_congr G.induceUnivIso, hG]
  obtain ⟨S,hS,hs⟩ := Nat.find_spec hP
  refine ⟨S,hs,?_⟩
  intro T ht
  have hHom := G.induceHomOfLE (show (T : Set V) ⊆ (S : Set V) from Finset.coe_subset.mpr ht.le)
  have hle := chromaticNumber_mono_of_hom hHom.toHom
  have htane : (G.induce (T : Set V)).chromaticNumber ≠ (k : ℕ∞) := by
    intro he
    have hh : P T.card := ⟨T,rfl,he⟩
    have hmin := Nat.find_min' hP hh
    have hlt := Finset.card_lt_card ht
    omega
  exact lt_of_le_of_ne (hle.trans_eq hs) htane


open Filter
open Erdos87

private def critical (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∀ T : Finset V, T ⊂ S →
    (G.induce (T : Set V)).chromaticNumber < (k : ℕ∞)

/-- Small critical cores, in the range of Gallai's decomposition theorem. -/
def H1 : Prop := ∀ ε > (0 : ℝ), ε < 1 → ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Finset V),
      (G.induce (S : Set V)).chromaticNumber = (k : ℕ∞) → critical G S k →
      ¬ completeGraph (Fin (k - 1)) ⊑ G.induce (S : Set V) →
      (S.card : ℝ) ≤ (1 - ε) ^ k * (diagonalRamsey k : ℝ) →
      S.card ≤ 2*k-2 →
      (diagonalGraphRamsey (G.induce (S : Set V)) : ℝ) >
        (1 - ε) ^ k * (diagonalRamsey k : ℝ)

/-- Critical cores above Gallai's order range. -/
def H2 : Prop := ∀ ε > (0 : ℝ), ε < 1 → ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Finset V),
      (G.induce (S : Set V)).chromaticNumber = (k : ℕ∞) → critical G S k →
      ¬ completeGraph (Fin (k - 1)) ⊑ G.induce (S : Set V) →
      (S.card : ℝ) ≤ (1 - ε) ^ k * (diagonalRamsey k : ℝ) →
      2*k-2 < S.card →
      (diagonalGraphRamsey (G.induce (S : Set V)) : ℝ) >
        (1 - ε) ^ k * (diagonalRamsey k : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos87_erdos_87_parts_i_R1.H2 := by
  classical
  intro hsmall hlarge ε hε hε1
  filter_upwards [hsmall ε hε hε1,hlarge ε hε hε1] with k hs hl
  intro V _ G hG hnoc hcard
  obtain ⟨S,hS,hcrit⟩ := minimal_chromatic_core G k hG
  let f : G.induce (S : Set V) ↪g G := SimpleGraph.Embedding.induce _
  have hcont : G.induce (S : Set V) ⊑ G := ⟨⟨f.toHom, f.injective⟩⟩
  have hno : ¬ completeGraph (Fin (k-1)) ⊑ G.induce (S : Set V) :=
    fun h => hnoc (h.trans hcont)
  have hc : (S.card : ℝ) ≤ (1-ε)^k*(diagonalRamsey k : ℝ) := by
    have hbound := Finset.card_le_univ S
    exact (by exact_mod_cast hbound : (S.card : ℝ) ≤ Fintype.card V).trans hcard
  have hR : (diagonalGraphRamsey (G.induce (S : Set V)) : ℝ) ≤ diagonalGraphRamsey G := by
    exact_mod_cast OMA.R_Erdos87_erdos_87_parts_i_R1.graphRamsey_mono hcont
  by_cases hSsmall : S.card ≤ 2*k-2
  · exact (hs V G S hS hcrit hno hc hSsmall).trans_le hR
  · exact (hl V G S hS hcrit hno hc (lt_of_not_ge hSsmall)).trans_le hR

end OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1
