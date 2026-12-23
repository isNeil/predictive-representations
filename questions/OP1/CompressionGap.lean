import questions.OP1.Bounds
open Matrix Open172
namespace OP1Proof
noncomputable section
set_option maxHeartbeats 1200000

theorem sharp {a b c s : ℝ} (hyp : strip a b c s) {d : ℕ}
    (U V R H : Mat d) (hv : valid s U V R H) :
    sqF (compression a b c U V R H) + ((top a b c)^2-s^4)*sqF R +
    (a*gap a b c - 2*((b+c)/2)^2)*sqF V ≤ (d : ℝ)*(top a b c)^2 := by
  obtain ⟨hc, hcb, hca, _, _, hs, hk, _, _⟩ := hyp
  let l := top a b c
  let m := (a-gap a b c)/2
  let k := (b+c)/2
  let A := (1/2 : ℝ) • (H + Hᵀ)
  let B := (1/2 : ℝ) • (H - Hᵀ)
  have ha : Aᵀ = A := by simp [A, add_comm]
  have hb : Bᵀ = -B := by simp [B, ← smul_neg]
  have hsum : A+B = H := by
    ext i j
    simp [A,B]
    ring
  have hsub : A-B = Hᵀ := by
    rw [← hsum, Matrix.transpose_add, ha, hb, sub_eq_add_neg]
  have hu : Uᵀ*U = 1 - Vᵀ*V - Rᵀ*R := by
    have hu0 := hv.1
    unfold gram at hu0
    rw [← hu0]
    abel
  have sh : 0 < s^4 := by
    have h0 : 0 < s^2 := by nlinarith [hs 1 0, sq_nonneg a]
    nlinarith [sq_pos_of_pos h0]
  have hp : ∀ Z, 0 ≤ loss (s^4) (A+B) Z := by
    rw [hsum]
    exact contract hv.2
  have hm : ∀ Z, 0 ≤ loss (s^4) (A-B) Z := by
    rw [hsub, ← hsum]
    exact dual sh hp
  have g : l-m = gap a b c := by unfold l m top; ring
  have diff : l^2-m^2 = a*gap a b c := by unfold l m top; ring
  have ap : 0 < a := lt_of_lt_of_le hc hca
  have gd : 0 < gap a b c := by unfold gap; positivity
  have kk : 0 < k := by unfold k; linarith
  have h2 : 2*k^2 ≤ (l-m)^2 := by
    rw [g]
    have gx : (gap a b c)^2 = a^2+(b-c)^2 :=
      Real.sq_sqrt (by positivity)
    change 2*k^2 < a * gap a b c at hk
    nlinarith [sq_nonneg (gap a b c-a), sq_nonneg (b-c)]
  have hd : 0 < l-m := g.symm ▸ gd
  have hdk : k ≤ l-m := by nlinarith
  have result := bound l m k (s^4) U V R A B hu ha hb hp hm hd kk hdk h2
  rw [diff, Matrix.trace_one, Fintype.card_fin, n_eq, n_eq, n_eq] at result
  unfold cost at result
  rw [hsum] at result
  change sqF (l • (Uᵀ*U) + m • (Vᵀ*V) + k • (Uᵀ*V-Vᵀ*U) + Rᵀ*(H*R)) +
    (l^2-s^4)*sqF R + (a*gap a b c-2*k^2)*sqF V ≤ (d:ℝ)*l^2
  linarith only [result]

theorem op1 : Open172.CompressionGap := by
  intro a b c s hyp
  let r := (top a b c)^2 - s^4
  let v := a*gap a b c - 2*((b+c)/2)^2
  have hr : 0 < r := by
    unfold r
    have hl := hyp.2.2.2.2.2.2.2.1
    nlinarith [sq_nonneg s]
  have hv : 0 < v := sub_pos.mpr hyp.2.2.2.2.2.2.1
  refine ⟨min r v, lt_min hr hv, ?_⟩
  intro d _ U V R H h
  have hs := sharp hyp U V R H h
  have nr := nn R
  have nv := nn V
  rw [n_eq] at nr nv
  have h1 := mul_le_mul_of_nonneg_right (min_le_left r v) nr
  have h2 := mul_le_mul_of_nonneg_right (min_le_right r v) nv
  unfold r v at *
  linarith only [h1,h2,hs]
end
end OP1Proof
#check (OP1Proof.op1 : Open172.CompressionGap)
#print axioms OP1Proof.op1
#print axioms OP1Proof.sharp
