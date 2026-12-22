import NextGrowth
import Mathlib.Analysis.InnerProductSpace.Basic

/- Questions 5 and 8. Hilbert space reduction for a shared forecast with
   a simultaneous head predicting the future background.
   In the paper H is vector-valued L2. X indexes feasible deliveries,
   including both heads. The hypotheses on the weights are the three
   Parseval expansions in Appendix B, prior to the spectral bound. -/
noncomputable section
open scoped RealInnerProductSpace
namespace Growing170

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem orthogonalRisk (y m p : H)
    (h : ⟪y - m, m - p⟫ = 0) :
    ‖y - p‖ ^ 2 = ‖y - m‖ ^ 2 + ‖m - p‖ ^ 2 := by
  calc
    _ = ‖(y-m)+(m-p)‖ ^ 2 := by rw [sub_add_sub_cancel]
    _ = _ := by rw [norm_add_sq_real, h, mul_zero, add_zero]

/-- A single background witness attains the full weighted risk minimum.
    The gap controls all energy involving the task block, at every
    nonnegative auxiliary weight, including zero. -/
theorem sharedMinimum {X I : Type*} {a b d t : ℝ}
    (hb : 0 < b) (hab : b < a) (ha : a < 1) (ht : 0 ≤ t)
    (A A' : H) (y mean pred aux : X → H)
    (i j : I → ℕ) (hn : ∀ n, 0 < i n + j n)
    (p : X → I → ℝ) (mass : X → ℝ)
    (hp : ∀ x n, 0 ≤ p x n)
    (hsum : ∀ x, HasSum (p x) d)
    (htask : ∀ x, HasSum (fun n => if j n = 0 then 0 else p x n) (mass x))
    (hscore : ∀ x, HasSum (fun n => (a ^ i n * b ^ j n)^2 * p x n) (‖mean x‖ ^ 2))
    (hy : ∀ x, ‖y x‖ ^ 2 = d) (hA : ‖A‖ ^ 2 = d) (hA' : ‖A'‖ ^ 2 = d)
    (hm : ∀ x, ⟪y x - mean x, mean x⟫ = 0)
    (hf : ∀ x, ⟪y x - mean x, mean x - pred x⟫ = 0)
    (hu : ⟪A' - a • A, a • A⟫ = 0)
    (hv : ∀ x, ⟪A' - a • A, a • A - aux x⟫ = 0)
    (z : X) (hmz : mean z = a • A)
    (hpz : pred z = a • A) (haz : aux z = a • A) :
    let cost := fun x => ‖y x - pred x‖^2 + t * ‖A' - aux x‖^2
    let floorRisk := (1+t) * d * (1-a^2)
    IsLeast (Set.range cost) floorRisk ∧
      (∀ x, (a^2-b^2) * mass x ≤ cost x - floorRisk) ∧
      ∀ x, IsLeast (Set.range cost) (cost x) → mass x = 0 := by
  intro cost floorRisk
  have hgap : 0 < a^2-b^2 := by nlinarith [mul_pos (sub_pos.mpr hab) (add_pos (hb.trans hab) hb)]
  have hm0 (x : X) : 0 ≤ mass x := by
    apply (htask x).nonneg
    intro n
    split
    · exact le_rfl
    · exact hp x n
  have ha2 : ‖a • A‖ ^ 2 = a^2*d := by
    rw [norm_smul, mul_pow, hA, Real.norm_eq_abs, sq_abs]
  have hv0 : ‖A' - a • A‖ ^ 2 = d-a^2*d := by
    have hh := orthogonalRisk A' (a • A) 0 (by simpa using hu)
    rw [sub_zero, sub_zero, hA', ha2] at hh
    linarith only [hh]
  have expand (x : X) :
      cost x = d - ‖mean x‖^2 + ‖mean x - pred x‖^2 +
        t * (d - a^2*d + ‖a • A - aux x‖^2) := by
    have hx := orthogonalRisk (y x) (mean x) 0 (by simpa using hm x)
    rw [sub_zero, sub_zero, hy] at hx
    have hres : ‖y x - mean x‖^2 = d - ‖mean x‖^2 := by linarith only [hx]
    unfold cost
    rw [orthogonalRisk _ _ _ (hf x), orthogonalRisk _ _ _ (hv x), hres, hv0]
  have lower (x : X) : (a^2-b^2)*mass x ≤ cost x - floorRisk := by
    have hspec := JNext.splitScore (fun n => (a^i n*b^j n)^2) (p x)
      (fun n => j n = 0) a b (mass x) d (‖mean x‖^2) (hp x)
      (fun n => JNext.splitWorld hb hab ha (i n) (j n) (hn n))
      (hsum x) (htask x) (hscore x)
    rw [expand]
    unfold floorRisk
    linarith only [hspec, sq_nonneg ‖mean x - pred x‖,
      mul_nonneg ht (sq_nonneg ‖a • A - aux x‖)]
  have least : IsLeast (Set.range cost) floorRisk := by
    constructor
    · refine ⟨z, ?_⟩
      rw [expand, hmz, hpz, haz, sub_self, norm_zero, ha2]
      unfold floorRisk
      ring
    · rintro _ ⟨x,rfl⟩
      exact sub_nonneg.mp ((mul_nonneg hgap.le (hm0 x)).trans (lower x))
  refine ⟨least, lower, ?_⟩
  intro x hx
  have hx' := lower x
  rw [hx.unique least, sub_self] at hx'
  exact le_antisymm (le_of_mul_le_mul_left (by simpa using hx' : (a^2-b^2)*mass x ≤ (a^2-b^2)*0) hgap) (hm0 x)

end Growing170
#print axioms Growing170.orthogonalRisk
#print axioms Growing170.sharedMinimum
