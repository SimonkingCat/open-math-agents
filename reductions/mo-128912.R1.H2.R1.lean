import OMAReductions.R_mo_128912_R1

/-!
MO-128912, subcritical branch. The elementary first-moment estimate uses
the actual area π of a unit planar disk. At larger subcritical intensities,
exponential decay of the size of the origin cluster is sufficient.
-/

open OMA.S_mo_128912 MeasureTheory
open scoped ENNReal NNReal

namespace OMA.R_mo_128912_R1_H2_R1

def H1 : Prop :=
  (∀ (lam : ℝ≥0) (n : ℕ), processLaw lam {ω | ∃ y, n ≤ (hops (sites ω) y).toNat} ≤
    ((lam:ℝ≥0∞)*ENNReal.ofReal Real.pi)^n) ∧
  ∀ (s : Set Plane) (y : Plane), ((hops s y).toNat : ℕ∞) ≤ {x : Plane | hops s x ≠ ⊤}.encard

def H2 : Prop := ∀ lam : ℝ≥0, 1 ≤ (lam:ℝ)*Real.pi → (lam:ℝ≥0∞) < criticalIntensity →
  ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ,
    processLaw lam {ω | (n:ℕ∞) ≤ {x : Plane | hops (sites ω) x ≠ ⊤}.encard} ≤ ENNReal.ofReal (C*q^n)

theorem main : H1 → H2 → OMA.R_mo_128912_R1.H2 := by
  rintro ⟨hfirst,hsize⟩ hsharp lam _ hsub choose _ _
  by_cases h : (lam:ℝ)*Real.pi < 1
  · refine ⟨1,(lam:ℝ)*Real.pi,zero_le_one,by positivity,h,fun n => ?_⟩
    refine (measure_mono (show {ω | n ≤ (hops (sites ω) (choose (sites ω))).toNat} ⊆
      {ω | ∃ y, n ≤ (hops (sites ω) y).toNat} from fun ω hn => ⟨choose (sites ω),hn⟩)).trans
      ((hfirst lam n).trans_eq ?_)
    simp [ENNReal.ofReal_pow (mul_nonneg lam.coe_nonneg Real.pi_nonneg),
      ENNReal.ofReal_mul lam.coe_nonneg]
  · obtain ⟨C,q,hC,hq,hq1,ht⟩ := hsharp lam (le_of_not_gt h) hsub
    refine ⟨C,q,hC,hq,hq1,fun n => (measure_mono ?_).trans (ht n)⟩
    intro ω hn
    exact (show (n:ℕ∞) ≤ ((hops (sites ω) (choose (sites ω))).toNat:ℕ∞) by exact_mod_cast hn).trans
      (hsize (sites ω) (choose (sites ω)))

end OMA.R_mo_128912_R1_H2_R1
