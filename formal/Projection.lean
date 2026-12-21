import formal.Rules
namespace HP
open Pilot
noncomputable section

theorem score_difference {n : ℕ} (x u : Fin n → ℝ) (e : Fin n → Bool) :
    score (fun i => x i - u i) e = score x e - score u e := by
  unfold score
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hi : e i <;> simp [hi];ring

theorem sum_zero {n : ℕ} (x : Fin n → ℝ) (f : ℝ → ℝ) :
    ∑ e, f (score x e) = 2^n * avg (List.ofFn x) f 0 := by
  simpa using cube x f 0

/-- Unit-variance Gaussian comparison on a scaled error vector. -/
theorem error_price (Q : ℝ → ℝ) (input : NormalInput Q) (a : List ℝ) (s t : ℝ)
    (hs : 0 < s) (ht : 0 ≤ t) (ev : s^2 * energy a ≤ 1) :
    avg a (win t) 0 ≤ 159/50*Q (s*t) := by
  rw [← scaleProb a s hs t 0,mul_zero]
  exact input _ (by rwa [scaleEnergy]) _ (mul_nonneg hs.le ht)

/-- High rows are priced separately. The low rows are charged once to
the shared error sum, with no independence assumption on that error. -/
theorem projection {n : ℕ} (x u : Fin n → ℝ) (Q : ℝ → ℝ) (input : NormalInput Q)
    (s t h c : ℝ) (hs : 0 < s) (hh : h ≤ t)
    (dist : s^2 * (∑ i, (x i - u i)^2) ≤ 1)
    (high : (∑ e, if h < score u e then win t (score x e) else 0) ≤
      2^n * (c-159/50*Q (s*(t-h)))) :
    tail x t ≤ c := by
  let v : Fin n → ℝ := fun i => x i-u i
  have ev : s^2*energy (List.ofFn v) ≤ 1 := by rw [energyVec]; exact dist
  have err := error_price Q input _ _ _ hs (sub_nonneg.mpr hh) ev
  have pt (e : Fin n → Bool) : win t (score x e) ≤
      (if h < score u e then win t (score x e) else 0) + win (t-h) (score v e) := by
    split
    · exact le_add_of_nonneg_right (win_nonneg _ _)
    · rw [zero_add,show score v e = _ from score_difference x u e]
      apply win_le; linarith
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => pt e)
  rw [Finset.sum_add_distrib,sum_zero x,sum_zero v] at hsum
  rw [tail_eq]
  have pos : 0 < (2:ℝ)^n := by positivity
  apply le_of_mul_le_mul_left _ pos
  linarith only [hsum,high,mul_le_mul_of_nonneg_left err pos.le]

end
end HP
