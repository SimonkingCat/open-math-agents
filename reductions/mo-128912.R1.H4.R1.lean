import OMAReductions.R_mo_128912_R1

/-!
At positive intensity the maximum finite hop count among the Delaunay neighbors
is realized by a measurable choice that depends only on the point set. This
separates the measurable selection from the critical probability estimate.
-/

open OMA.S_mo_128912 MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.R_mo_128912_R1_H4_R1

/-- An admissible selection realizes at least the tail probability of witnessing
some Delaunay neighbor with a given finite hop count. -/
def H1 : Prop := ∀ lam : ℝ≥0, 0 < lam → ∃ choose : Set Plane → Plane,
  Measurable (fun ω => choose (sites ω)) ∧
  (∀ᵐ ω ∂processLaw lam, DelaunayNeighbor (sites ω) (choose (sites ω))) ∧
  0 < processLaw lam (connectionEvent choose) ∧ ∀ n : ℕ,
    MeasurableSet {ω : Sample | ∃ x, DelaunayNeighbor (sites ω) x ∧ n ≤ (hops (sites ω) x).toNat} ∧
    (processLaw lam).real {ω | ∃ x, DelaunayNeighbor (sites ω) x ∧ n ≤ (hops (sites ω) x).toNat} ≤
      (processLaw lam).real {ω | n ≤ (hops (sites ω) (choose (sites ω))).toNat}

/-- At critical intensity, the existence of a Delaunay detour has an unbounded
square-times-tail along natural thresholds. -/
def H2 : Prop := ∀ lam : ℝ≥0, 0 < lam → 1 ≤ 9 * (lam : ℝ) → (lam : ℝ≥0∞) = criticalIntensity →
  ∀ B : ℝ, ∃ n : ℕ, B < (n : ℝ)^2 * (processLaw lam).real
    {ω | ∃ x, DelaunayNeighbor (sites ω) x ∧ n ≤ (hops (sites ω) x).toNat}

theorem main : H1 → H2 → OMA.R_mo_128912_R1.H4 := by
  intro hsel htail lam hpos hl hcrit
  obtain ⟨choose,hc,hd,hp,hdom⟩ := hsel lam hpos
  refine ⟨choose,hc,hd,hp,fun B => ?_⟩
  obtain ⟨n,hn⟩ := htail lam hpos hl hcrit B
  exact ⟨n,hn.trans_le (mul_le_mul_of_nonneg_left (hdom n).2 (sq_nonneg _))⟩

end OMA.R_mo_128912_R1_H4_R1
