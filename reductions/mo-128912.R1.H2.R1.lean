import OMAReductions.R_mo_128912_R1

/-!
MO-128912, subcritical branch. Successive steps of a geodesic avoid the
previous vertex's unit disk. The overlap contains a full disk of radius
one half. At larger subcritical intensities, an exponential cluster-size
tail is sufficient.
-/

open OMA.S_mo_128912 MeasureTheory
open scoped ENNReal NNReal

namespace OMA.R_mo_128912_R1_H2_R1

def H1 : Prop :=
  (∀ (lam : ℝ≥0) (n : ℕ), processLaw lam {ω | ∃ y, n ≤ (hops (sites ω) y).toNat} ≤
    ENNReal.ofReal (4/3) * ENNReal.ofReal (3*(lam:ℝ)*Real.pi/4)^n) ∧
  ∀ (s : Set Plane) (y : Plane), ((hops s y).toNat : ℕ∞) ≤ {x : Plane | hops s x ≠ ⊤}.encard

def H2 : Prop := ∀ lam : ℝ≥0, 4 ≤ 3*(lam:ℝ)*Real.pi → (lam:ℝ≥0∞) < criticalIntensity →
  ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ,
    processLaw lam {ω | (n:ℕ∞) ≤ {x : Plane | hops (sites ω) x ≠ ⊤}.encard} ≤ ENNReal.ofReal (C*q^n)

theorem main : H1 → H2 → OMA.R_mo_128912_R1.H2 := by
  rintro ⟨hfirst,hsize⟩ hsharp lam _ hsub choose _ _
  by_cases h : 3*(lam:ℝ)*Real.pi < 4
  · refine ⟨4/3,3*(lam:ℝ)*Real.pi/4,by norm_num,by positivity,by linarith,fun n => ?_⟩
    refine (measure_mono (show {ω | n ≤ (hops (sites ω) (choose (sites ω))).toNat} ⊆
      {ω | ∃ y, n ≤ (hops (sites ω) y).toNat} from fun ω hn => ⟨choose (sites ω),hn⟩)).trans
      ((hfirst lam n).trans_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4/3), ENNReal.ofReal_pow (by positivity)]
  · obtain ⟨C,q,hC,hq,hq1,ht⟩ := hsharp lam (le_of_not_gt h) hsub
    refine ⟨C,q,hC,hq,hq1,fun n => (measure_mono ?_).trans (ht n)⟩
    intro ω hn
    exact (show (n:ℕ∞) ≤ ((hops (sites ω) (choose (sites ω))).toNat:ℕ∞) by exact_mod_cast hn).trans
      (hsize (sites ω) (choose (sites ω)))

end OMA.R_mo_128912_R1_H2_R1
