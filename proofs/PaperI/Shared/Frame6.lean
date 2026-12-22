import Couple
noncomputable section
open Matrix Finset MeasureTheory
open scoped Matrix RealInnerProductSpace
namespace Ia6
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def mix (x : J → H) (O : Matrix J J ℝ) (i : J) := ∑ j, O j i • x j

def cov (x y : J → H) : Matrix J J ℝ := Matrix.of fun i j => ⟪x i,y j⟫

omit [DecidableEq J] in
lemma mix_cov (x y : J → H) (O : Matrix J J ℝ) :
    cov (mix x O) (mix y O) = Oᵀ * cov x y * O := by
  ext i j
  simp only [cov, of_apply, mix, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Matrix.mul_apply,transpose_apply,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma mix_diagonal (x : J → H) : ∃ O : Matrix J J ℝ, Oᵀ * O = 1 ∧
    ∀ i j, i ≠ j → ⟪mix x O i,mix x O j⟫ = 0 := by
  have ha : (cov x x).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    exact real_inner_comm _ _
  let O : Matrix J J ℝ := ha.eigenvectorUnitary
  have ho : Oᵀ * O = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact unitary.coe_star_mul_self _
  refine ⟨O,ho,fun i j h => ?_⟩
  change cov (mix x O) (mix x O) i j = 0
  rw [mix_cov]
  have eq := ha.star_mul_self_mul_eq_diagonal
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at eq
  have he : Oᵀ * cov x x * O = diagonal ha.eigenvalues := by
    simpa [O, Matrix.mul_assoc, Function.comp_def] using eq
  rw [he, diagonal_apply_ne _ h]

lemma mix_norm (x : J → H) (O : Matrix J J ℝ) (ho : Oᵀ * O = 1) :
    ∑ i, ‖mix x O i‖^2 = ∑ i, ‖x i‖^2 := by
  have ht (u : J → H) : (cov u u).trace = ∑ i, ‖u i‖^2 := by
    simp [cov, trace, real_inner_self_eq_norm_sq]
  rw [← ht,← ht, mix_cov, trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp ho,
    Matrix.one_mul]

lemma mix_energy (M O : Matrix J J ℝ) (ho : Oᵀ * O = 1) :
    (∑ i, ∑ j, (Oᵀ * M * O) i j ^ 2) = ∑ i, ∑ j, M i j ^ 2 := by
  have ht (U : Matrix J J ℝ) : (U * Uᵀ).trace = ∑ i, ∑ j, U i j ^ 2 := by
    simp [trace,Matrix.mul_apply,sq]
  rw [← ht,← ht,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc O,
    Matrix.mul_eq_one_comm.mp ho,Matrix.one_mul, ← Matrix.mul_assoc,
    trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp ho, Matrix.one_mul]

omit [Fintype J] [DecidableEq J] in
lemma unit_frame (x : J → H) (hx : ∀ i j, i ≠ j → ⟪x i,x j⟫ = 0)
    (S : Finset J) (h : ∀ i ∈ S, 0 < ‖x i‖^2) :
    Orthonormal ℝ (fun i : S => ‖x i.val‖⁻¹ • x i.val) := by
  constructor
  · intro i
    have hn : ‖x i.val‖ ≠ 0 := fun e => by simpa [e] using h i i.property
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hn]
  · intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right, hx _ _ (fun e => hij (Subtype.ext e)),
      mul_zero,mul_zero]

omit [Fintype J] [DecidableEq J] in
lemma expand_unit (x : H) : √(‖x‖^2) • (‖x‖⁻¹ • x) = x := by
  rw [Real.sqrt_sq (norm_nonneg _)]
  by_cases h : x = 0
  · simp [h]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

lemma split_gram (x y : J → H) (h : cov (x+y) (x+y) = 1)
    (hxy : cov x y = 0) :
    ∃ O : Matrix J J ℝ, Oᵀ * O = 1 ∧
    (∀ i, ‖mix x O i‖^2 + ‖mix y O i‖^2 = 1) ∧
    (∀ i j, i ≠ j → ⟪mix x O i,mix x O j⟫ = 0) ∧
    (∀ i j, i ≠ j → ⟪mix y O i,mix y O j⟫ = 0) := by
  obtain ⟨O,ho,hx⟩ := mix_diagonal x
  have eq : cov x x + cov y y = 1 := by
    rw [← h]
    ext i j
    have e (i j : J) : ⟪x i,y j⟫ = 0 := congrArg (fun M => M i j) hxy
    simp [cov,inner_add_left,inner_add_right,e,show ⟪y i,x j⟫ = 0 from (real_inner_comm _ _).trans (e j i)]
  have ht : cov (mix x O) (mix x O) + cov (mix y O) (mix y O) = 1 := by
    rw [mix_cov,mix_cov,← Matrix.add_mul,← Matrix.mul_add,eq,Matrix.mul_one,ho]
  refine ⟨O,ho,fun i => ?_,hx,fun i j hij => ?_⟩
  · simpa [cov,real_inner_self_eq_norm_sq] using congrArg (fun M => M i i) ht
  · simpa [cov,hx i j hij, Matrix.one_apply,hij] using congrArg (fun M => M i j) ht

omit [DecidableEq J] in
lemma mix_map (K : H →L[ℝ] H) (x : J → H) (O : Matrix J J ℝ) :
    K ∘ mix x O = mix (K ∘ x) O := by
  ext i
  simp [mix]

lemma energy_invariant (K : H →L[ℝ] H) (x : J → H) (O : Matrix J J ℝ) (ho : Oᵀ * O = 1) :
    (∑ i, ∑ j, ⟪mix x O i, K (mix x O j)⟫ ^ 2) = ∑ i, ∑ j, ⟪x i,K (x j)⟫ ^ 2 := by
  change (∑ i, ∑ j, cov (mix x O) (K ∘ mix x O) i j ^ 2) = _
  rw [mix_map, mix_cov, mix_energy _ O ho]
  rfl
end Ia6
#print axioms Ia6.mix
#print axioms Ia6.cov
#print axioms Ia6.mix_cov
#print axioms Ia6.mix_diagonal
#print axioms Ia6.mix_norm
#print axioms Ia6.mix_energy
#print axioms Ia6.unit_frame
#print axioms Ia6.expand_unit
#print axioms Ia6.split_gram
#print axioms Ia6.mix_map
#print axioms Ia6.energy_invariant
