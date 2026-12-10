import OMAReductions.R_mo_128912_R1

/-! A finite-size criterion for the planar homogeneous Boolean process with
fixed grain radius one half. All crossings and conditioning events refer to
the point set in the question. -/

open OMA.S_mo_128912 MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

namespace OMA.R_mo_128912_R1_H3_R2

/-- One high-probability horizontal crossing of the reference rectangle gives
all natural moments, conditioned on connection to a selected Delaunay neighbor. -/
def H1 : Prop :=
  let misses := fun (r : ℝ) => {ω : Sample | ¬ ∃ a b : Plane, a 0 = 0 ∧ b 0 = 3*r ∧
    ∃ γ : Path a b, range γ ⊆ (⋃ w : ↥(sites ω), closedBall (w:Plane) (1/2)) ∩
      {z | ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ (!₂[3*r,r] : Plane) j}}
  ∀ (lam : ℝ≥0) (r : ℝ), 0 < lam → 32 ≤ r → processLaw lam (misses r) ≤ ENNReal.ofReal (1/100) →
  ∀ choose : Set Plane → Plane, Measurable (fun ω => choose (sites ω)) →
    (∀ᵐ ω ∂processLaw lam, DelaunayNeighbor (sites ω) (choose (sites ω))) →
    0 < processLaw lam (connectionEvent choose) → ∀ k : ℕ,
    Integrable (fun ω => ((hops (sites ω) (choose (sites ω))).toNat : ℝ)^k)
      (cond (processLaw lam) (connectionEvent choose))

/-- For each supercritical intensity, some reference rectangle of aspect
ratio three has occupied horizontal crossing probability at least 99 percent. -/
def H2 : Prop :=
  let misses := fun (r : ℝ) => {ω : Sample | ¬ ∃ a b : Plane, a 0 = 0 ∧ b 0 = 3*r ∧
    ∃ γ : Path a b, range γ ⊆ (⋃ w : ↥(sites ω), closedBall (w:Plane) (1/2)) ∩
      {z | ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ (!₂[3*r,r] : Plane) j}}
  ∀ lam : ℝ≥0, 1 ≤ 9*(lam:ℝ) → criticalIntensity < (lam:ℝ≥0∞) →
    ∃ r : ℝ, 32 ≤ r ∧ processLaw lam (misses r) ≤ ENNReal.ofReal (1/100)

theorem main : H1 → H2 → OMA.R_mo_128912_R1.H3 := by
  intro hm hs lam hscale hsuper
  have hl : 0 < lam := by exact_mod_cast (show 0 < (lam:ℝ) by linarith)
  obtain ⟨r,hr,hprob⟩ := hs lam hscale hsuper
  intro choose hc hd hp
  refine ⟨1,by norm_num,?_⟩
  have h3 := hm lam r hl hr hprob choose hc hd hp 3
  change Integrable (fun ω => ((hops (sites ω) (choose (sites ω))).toNat : ℝ)^((2:ℝ)+1))
    (cond (processLaw lam) (connectionEvent choose))
  simpa only [show (2:ℝ)+1=(3:ℕ) by norm_num,Real.rpow_natCast] using h3

end OMA.R_mo_128912_R1_H3_R2
