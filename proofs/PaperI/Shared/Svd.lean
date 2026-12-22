import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open Matrix
open scoped Matrix
namespace Ia5
variable {I : Type*} [Fintype I] [DecidableEq I] {T : Matrix I I ℝ} {s : ℝ}

lemma factor (hi : ∀ x, T *ᵥ x = 0 → x = 0)
    (hs : 0 ≤ s) (hb : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ s^2 * (x ⬝ᵥ x)) :
    ∃ (L R : Matrix I I ℝ) (σ : I → ℝ), Lᵀ * L = 1 ∧ Rᵀ * R = 1 ∧
      T = L * diagonal σ * Rᵀ ∧ ∀ i, 0 ≤ σ i ∧ σ i ≤ s := by
  have ha : (Tᵀ * T).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  let R : Matrix I I ℝ := ha.eigenvectorUnitary
  let v := ha.eigenvalues
  have hr : Rᵀ * R = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact unitary.coe_star_mul_self _
  let M := T * R
  have hm : Mᵀ * M = diagonal v := by
    have eq := ha.star_mul_self_mul_eq_diagonal
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at eq
    simpa [M,R,v, transpose_mul, Matrix.mul_assoc, Function.comp_def] using eq
  have col (N : Matrix I I ℝ) (i : I) : N.col i ⬝ᵥ N.col i = (Nᵀ * N) i i := by
    simp [Matrix.mul_apply, dotProduct]
  have hn (i : I) : R.col i ⬝ᵥ R.col i = 1 := by rw [col, hr, Matrix.one_apply_eq]
  have he (i : I) : (T *ᵥ R.col i) ⬝ᵥ (T *ᵥ R.col i) = v i := by
    change M.col i ⬝ᵥ M.col i = v i
    rw [col, hm, diagonal_apply_eq]
  have hp (i : I) : 0 < v i := by
    rw [← he]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg _) ?_
    intro hz
    have hx := hi _ (dotProduct_self_eq_zero.mp hz.symm)
    have heq := hn i
    rw [hx, zero_dotProduct] at heq
    exact zero_ne_one heq
  let σ := fun i => Real.sqrt (v i)
  let D := diagonal (fun i => (σ i)⁻¹)
  have pos (i : I) : 0 < σ i := Real.sqrt_pos.mpr (hp i)
  have hsquare : diagonal σ * diagonal σ = diagonal v := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hp i).le)
  have inv : D * diagonal σ = 1 := by
    unfold D
    rw [diagonal_mul_diagonal]
    simp [fun i => (pos i).ne']
  refine ⟨M * D,R,σ,?_,hr,?_,?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, hm, ← hsquare,
        show Dᵀ = D from diagonal_transpose _, ← Matrix.mul_assoc D, ← Matrix.mul_assoc D,
        inv, Matrix.one_mul, Matrix.mul_eq_one_comm.mp inv]
  · rw [Matrix.mul_assoc M, inv, Matrix.mul_one]
    unfold M
    rw [Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp hr, Matrix.mul_one]
  · intro i
    have h := hb (R.col i)
    rw [he, hn, mul_one] at h
    exact ⟨(pos i).le, (Real.sqrt_le_iff).mpr ⟨hs,h⟩⟩

/-- Action of the specified Kronecker block, in two-block coordinates. -/
def block {D : Type*} [Fintype D] (T : Matrix (Bool × D) (Bool × D) ℝ) (a b c : ℝ) :=
  ∀ (x : Bool × D → ℝ) i,
    (T *ᵥ x) (false,i) = a * x (false,i) + b * x (true,i) ∧
    (T *ᵥ x) (true,i) = -c * x (false,i)

lemma block_inj {D : Type*} [Fintype D] {a b c : ℝ} {T : Matrix (Bool × D) (Bool × D) ℝ}
    (ht : block T a b c) (hc : 0 < c) (hb : c < b) (x : Bool × D → ℝ) (hx : T *ᵥ x = 0) :
    x = 0 := by
  funext ⟨k,i⟩
  obtain ⟨h1,h2⟩ := ht x i
  rw [hx, Pi.zero_apply] at h1 h2
  have e := (mul_eq_zero.mp h2.symm).resolve_left (neg_ne_zero.mpr hc.ne')
  rw [e,mul_zero,zero_add] at h1
  cases k
  · exact e
  · exact (mul_eq_zero.mp h1.symm).resolve_left (hc.trans hb).ne'
end Ia5

#print axioms Ia5.factor
#print axioms Ia5.block
#print axioms Ia5.block_inj
