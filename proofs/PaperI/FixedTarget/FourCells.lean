import AnglesI
open DirectionI
noncomputable section
namespace PredictiveGeometry.FourCells

def loss (a b c x y : ℝ) := 1 - (q a b c x y)^2

/-- Rows change the present encoder. Columns change the future target.
The first row wins in both fixed columns. The second wins on the diagonal. -/
theorem reversal {a b c t u : ℝ} (ha : 0 < a) (hbc : c < b) (hc : 0 < c)
    (hac : c ≤ a) (ht : 0 ≤ t) (htu : t < u) (hu : u ≤ cut a b c) :
    loss a b c t u < loss a b c u u ∧
    loss a b c u u < loss a b c t t ∧
    loss a b c t t < loss a b c u t := by
  have h₁ := (columns ha hbc hc hac ht htu hu ⟨ht.trans htu.le,hu⟩).1
  have h₂ := (path ha hbc hc ht htu hu).1
  have h₃ := (columns ha hbc hc hac ht htu hu ⟨ht,htu.le.trans hu⟩).1
  rw [← diagonal a b c t,← diagonal a b c u] at h₂
  exact ⟨sub_lt_sub_left h₁ 1,sub_lt_sub_left h₂ 1,sub_lt_sub_left h₃ 1⟩

#print axioms loss
#print axioms reversal
end PredictiveGeometry.FourCells
