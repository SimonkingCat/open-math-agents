import OMAReductions.R_mo_128912_R1_H4_R1

/-!
The occupied and vacant rectangle crossing estimates imply the critical
moment obstruction by resampling a central window shared by two perpendicular
strips. The quadratic number of resampled cells suffices for every power
strictly above two.
-/

open OMA.S_mo_128912 MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

namespace OMA.R_mo_128912_R1_H4_R1_H2_R2

/-- A lower bound for crossings of both phases in large rectangles at critical intensity. -/
def H1 : Prop :=
  let cross := fun (O : Set Plane) (lo hi : Plane) (i : Fin 2) =>
    ∃ a b : Plane, a i = lo i ∧ b i = hi i ∧
      ∃ γ : Path a b, range γ ⊆ O ∩ {x | ∀ j, lo j ≤ x j ∧ x j ≤ hi j}
  let rsw := fun (l : ℝ≥0) => ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, ∀ r : ℝ, (L:ℝ) ≤ r →
    ∀ (lo hi : Plane) (i : Fin 2), (∀ j, r ≤ hi j-lo j ∧ hi j-lo j ≤ 5*r) →
      c ≤ (processLaw l).real {ω | cross (⋃ z : sites ω, ball (z:Plane) (1/2)) lo hi i} ∧
      c ≤ (processLaw l).real {ω | cross (⋃ z : sites ω, closedBall (z:Plane) (1/2))ᶜ lo hi i}
  ∀ l : ℝ≥0, 0 < l → (l:ℝ≥0∞) = criticalIntensity → rsw l

/-- A local resampling and Palm comparison valid for any intensity satisfying the rectangle estimate. -/
def H2 : Prop :=
  let cross := fun (O : Set Plane) (lo hi : Plane) (i : Fin 2) =>
    ∃ a b : Plane, a i = lo i ∧ b i = hi i ∧
      ∃ γ : Path a b, range γ ⊆ O ∩ {x | ∀ j, lo j ≤ x j ∧ x j ≤ hi j}
  let rsw := fun (l : ℝ≥0) => ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, ∀ r : ℝ, (L:ℝ) ≤ r →
    ∀ (lo hi : Plane) (i : Fin 2), (∀ j, r ≤ hi j-lo j ∧ hi j-lo j ≤ 5*r) →
      c ≤ (processLaw l).real {ω | cross (⋃ z : sites ω, ball (z:Plane) (1/2)) lo hi i} ∧
      c ≤ (processLaw l).real {ω | cross (⋃ z : sites ω, closedBall (z:Plane) (1/2))ᶜ lo hi i}
  ∀ l : ℝ≥0, rsw l → ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ n : ℕ,
    B < (n:ℝ)^(2+ε) * (processLaw l).real
      {ω | ∃ x, DelaunayNeighbor (sites ω) x ∧ n ≤ (hops (sites ω) x).toNat}

theorem main : H1 → H2 → OMA.R_mo_128912_R1_H4_R1.H2 := by
  intro crossings comparison l hl _ hcrit
  exact comparison l (crossings l hl hcrit)

end OMA.R_mo_128912_R1_H4_R1_H2_R2
