import Entry
import Layers
noncomputable section
open Finset MeasureTheory Matrix
namespace Ia6
variable {J : Type*} [Fintype J] {s : ℝ} {N : J → J → ℝ}

lemma rows_cols (h : ∀ w : J → ℝ, (∑ i, (∑ j, N i j * w j)^2) ≤ (s^2)^2 * ∑ j, w j ^ 2) :
    (∀ i, (∑ j, N i j ^ 2) ≤ s^4) ∧ (∀ j, (∑ i, N i j ^ 2) ≤ s^4) := by
  classical
  constructor
  · intro i
    have hh := (single_le_sum (f := fun k => (∑ j, N k j * N i j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans (h (N i))
    rw [show (∑ j, N i j * N i j) = ∑ j, N i j ^ 2 by simp [sq],
      ← pow_mul] at hh
    by_cases hz : (∑ j, N i j ^ 2) = 0
    · rw [hz]; positivity
    have hp := lt_of_le_of_ne (sum_nonneg fun j _ => sq_nonneg (N i j)) (Ne.symm hz)
    exact le_of_mul_le_mul_right (by rw [← sq]; exact hh) hp
  · intro j
    simpa [Pi.single_apply, mul_ite, ite_pow, ← pow_mul] using h (Pi.single j 1)

variable {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype D] [DecidableEq D] {ν : Measure (Bool × D → ℝ)} [IsProbabilityMeasure ν]
  {X Y : Ω → Bool × D → ℝ} {T : Matrix (Bool × D) (Bool × D) ℝ} {a b c l t k : ℝ}
  [DecidableEq J] {M C : J → J → ℝ} {p q z : J → ℝ}

theorem coupled_gap (hx : MeasurePreserving X μ ν) (hy : MeasurePreserving Y μ ν)
    (hν : Ia5.standard ν) (hg : Ia5.centeredGaussian μ X Y)
    (hm : ∀ i j, (∫ ω, X ω i * Y ω j ∂μ) = T i j)
    (hT : Ia5.block T a b c) (hc : 0 < c) (hb : c < b)
    (hs : 0 ≤ s) (hs1 : s < 1)
    (hbound : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ s^2 * (x ⬝ᵥ x))
    (hl : 2*l = a+t) (ht : 0 < t) (ha : a ≤ l) (hk : 2*k^2 < a*t)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (he : ∀ i, p i + q i = 1)
    (rep : ∀ r : ℝ, 0 ≤ r → represented D (univ.filter (fun i => r < p i)) M z l t k)
    (P : Finset J) (v : P → Lp ℝ 2 ν)
    (hv : Orthonormal ℝ v) (hh : ∀ j, Ia5.tail (v j))
    (hN : ∀ (i j : P), N i j = ∫ ω, v i (X ω) * v j (Y ω) ∂μ)
    (hz : ∀ i j, i ∉ P ∨ j ∉ P → N i j = 0)
    (hC : ∀ i j, C i j = √(p i * p j) * M i j + √(q i * q j) * N i j) :
    (l^2-2*s^4) * (∑ i, q i) + (a*t-2*k^2) * (∑ i, p i * z i) ≤
      Fintype.card J * l^2 - (∑ i, ∑ j, C i j ^ 2) := by
  obtain ⟨hr, hcol⟩ := rows_cols (Ia5.padded hx hy hν hg hm hT hc hb hs hs1 hbound
    P P v v hv hv hh N hN hz)
  exact block_gap hl ht ha hk hp hq he rep hr hcol hC

omit [DecidableEq J] in
lemma rigidity {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hz : ∀ i, 0 ≤ z i)
    (he : ∀ i, p i + q i = 1)
    (h : A * (∑ i, q i) + B * (∑ i, p i * z i) ≤ 0) :
    ∀ i, q i = 0 ∧ z i = 0 := by
  have hx := sum_nonneg (s := univ) (fun i _ => hq i)
  have hy := sum_nonneg (s := univ) (fun i _ => mul_nonneg (hp i) (hz i))
  have x : (∑ i, q i) = 0 := by
    by_contra hn
    linarith only [h, mul_pos ha (lt_of_le_of_ne hx (Ne.symm hn)), mul_nonneg hb.le hy]
  have y : (∑ i, p i * z i) = 0 := by
    by_contra hn
    linarith only [h, mul_pos hb (lt_of_le_of_ne hy (Ne.symm hn)), mul_nonneg ha.le hx]
  intro i
  have eq := (sum_eq_zero_iff_of_nonneg (fun j _ => hq j)).mp x i (mem_univ _)
  refine ⟨eq, ?_⟩
  have ey := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp j) (hz j))).mp y i (mem_univ _)
  rwa [show p i = 1 by linarith [he i], one_mul] at ey
end Ia6

#print axioms Ia6.rows_cols
#print axioms Ia6.coupled_gap
#print axioms Ia6.rigidity
