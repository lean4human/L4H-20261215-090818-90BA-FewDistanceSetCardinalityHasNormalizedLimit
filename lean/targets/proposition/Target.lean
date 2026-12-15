import Mathlib

def wishpool_target_prop : Prop := (
let Point := fun d : ℕ => EuclideanSpace ℝ (Fin d)
let distanceCount := fun (d : ℕ) (A : Finset (Point d)) =>
  ({r : ℝ | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dist x y = r} : Set ℝ).ncard
let sizes := fun (d s : ℕ) =>
  {m : ℕ | ∃ A : Finset (Point d), A.card = m ∧ distanceCount d A ≤ s}
∀ s : ℕ, 1 ≤ s →
  ∃ g : ℕ → ℕ,
    (∀ d : ℕ, 1 ≤ d → IsGreatest (sizes d s) (g d)) ∧
    ∃ L : ℝ, Filter.Tendsto (fun d : ℕ => (g d : ℝ) / (d : ℝ) ^ s)
      Filter.atTop (nhds L)
)
