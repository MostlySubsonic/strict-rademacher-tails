import formal.Conditional

namespace HP
open Pilot
noncomputable section

/-- Two strict tails on one list. The scalar bound is required only when
the common lower threshold is nonnegative. The list may have zero energy. -/
theorem lastTwoCharge (xs : List ℝ) (a b L c : ℝ)
    (h : 0 ≤ a + b) (ha : L ≤ a) (hb : L ≤ b)
    (scalar : 0 ≤ L → avg xs (win L) 0 ≤ c) :
    avg xs (win a) 0 + avg xs (win b) 0 ≤ if L < 0 then 1 else 2*c := by
  split
  · have pt (x : ℝ) : win a x + win b (-x) ≤ 1 := by
      unfold win
      split <;> split <;> linarith
    have z := avg_mono xs _ (fun _ => 1) pt 0
    rw [avg_add,avg_neg,neg_zero,avg_constant] at z
    exact z
  · rename_i hL
    have bound (t : ℝ) (ht : L ≤ t) : avg xs (win t) 0 ≤ c :=
      (avg_mono xs _ _ (fun x => win_le (by linarith)) 0).trans (scalar (le_of_not_gt hL))
    rw [two_mul]
    exact add_le_add (bound a ha) (bound b hb)

/-- Exact price at zero variance, including a tie. -/
theorem zeroPrice (xs : List ℝ) (e : energy xs = 0) (L : ℝ) :
    avg xs (win L) 0 = if L < 0 then 1 else 0 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [energy] at e
    have hz : b = 0 := by nlinarith [energy_nonneg xs]
    have ex : energy xs = 0 := by nlinarith
    rw [avg,hz,add_zero,sub_zero,ih ex]
    ring

/-- Squared-distance step in Lemma 8. R denotes pi times the length
of the integer direction and u denotes its normalization. -/
theorem phaseDistance {ι : Type} (s : Finset ι) (a u : ι → ℝ) (W R D : ℝ)
    (ha : ∑ i ∈ s, (a i)^2 = 1) (hu : ∑ i ∈ s, (u i)^2 = 1)
    (hw : 0 < W) (hr : 0 < R) (_hd : 0 < D)
    (sep : 1/D ≤ ∑ i ∈ s, (a i-u i)^2) :
    (W-R)^2 + W*R/D ≤ ∑ i ∈ s, (W*a i - R*u i)^2 := by
  have lower := mul_le_mul_of_nonneg_left sep (mul_pos hw hr).le
  rw [← mul_div_assoc,mul_one] at lower
  have ident : ∑ i ∈ s, (W*a i - R*u i)^2 =
      (W-R)^2 + W*R*(∑ i ∈ s, (a i-u i)^2) := by
    calc
      _ = ∑ i ∈ s, ((W^2-W*R)*(a i)^2 + (R^2-W*R)*(u i)^2 + W*R*(a i-u i)^2) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
          ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,ha,hu]; ring
  rw [ident]
  exact add_le_add_left lower _

/-- Equal weights for a partition of the free positions. -/
theorem groupWeight (p : ℕ) (hp : 2 ≤ p) :
    0 < 1/(p:ℝ) ∧ 1/(p:ℝ) ≤ 1/2 ∧ (p:ℝ) * (1/(p:ℝ)) = 1 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  have pos : 0 < (p:ℝ) := by linarith
  refine ⟨one_div_pos.mpr pos, one_div_le_one_div_of_le (by norm_num) h, ?_⟩
  rw [← mul_div_assoc,mul_one,div_self pos.ne']

/-- Equal-weight matching on a fixed partition. Every threshold
is tested against the same remainder. Ties do not win. -/
theorem groupCost {ι : Type} (s : Finset ι) (t : ι → ℝ) (xs : List ℝ)
    (hp : 2 ≤ s.card) (mean : 0 ≤ ∑ i ∈ s, t i) :
    ∑ i ∈ s, avg xs (win (t i)) 0 ≤ (s.card:ℝ) - 1 := by
  classical
  have per (y : ℝ) (hy : 0 ≤ y) :
      ∑ i ∈ s, both (t i) y ≤ 2*((s.card:ℝ)-1) := by
    have bound (r : Finset ι) :
        ∑ i ∈ r, both (t i) y ≤ (r.card:ℝ)*2 := by
      calc
        _ ≤ ∑ _i ∈ r, (2:ℝ) := Finset.sum_le_sum (fun i _ => by
          unfold both
          linarith only [win_bound (t i) y,win_bound (t i) (-y)])
        _ = _ := by simp
    obtain ⟨i,hi,hti⟩ : ∃ i ∈ s, 0 ≤ t i := by
      by_contra! h
      have pos : 0 < s.card := by omega
      exact (not_lt_of_ge mean) (Finset.sum_neg h (Finset.card_pos.mp pos))
    let r := s.erase i
    have hc : r.card + 1 = s.card := by
      dsimp [r]
      rw [Finset.card_erase_of_mem hi]
      omega
    have pos : 0 < r.card := by omega
    have hr : (r.card:ℝ) + 1 = s.card := by exact_mod_cast hc
    rw [← Finset.sum_erase_add _ _ hi]
    change (∑ j ∈ r, both (t j) y) + both (t i) y ≤ _
    by_cases big : y ≤ t i
    · have hz : both (t i) y = 0 := by
        unfold both win
        rw [if_neg (by linarith),if_neg (by linarith),add_zero]
      linarith [bound r]
    obtain ⟨j,hj,htj⟩ : ∃ j ∈ r, -y ≤ t j := by
      by_contra! h
      have neg : ∑ j ∈ r, t j ≤ ∑ _j ∈ r, -y :=
        Finset.sum_le_sum (fun j hj => (h j hj).le)
      rw [Finset.sum_const,nsmul_eq_mul] at neg
      rw [← Finset.sum_erase_add _ _ hi] at mean
      change 0 ≤ (∑ j ∈ r, t j) + t i at mean
      have one : (1:ℝ) ≤ r.card := by exact_mod_cast pos
      linarith [mul_le_mul_of_nonneg_right one hy]
    have single (a : ℝ) (ha : -y ≤ a) : both a y ≤ 1 := by
      unfold both
      rw [show win a (-y) = 0 by unfold win; rw [if_neg (by linarith)], add_zero]
      exact win_bound a y
    have hc' : (r.erase j).card + 1 = r.card := by
      rw [Finset.card_erase_of_mem hj]
      omega
    have hr' : ((r.erase j).card:ℝ) + 1 = r.card := by exact_mod_cast hc'
    rw [← Finset.sum_erase_add _ _ hj]
    linarith [single (t i) (by linarith),single (t j) htj,bound (r.erase j)]
  let f (y : ℝ) := ∑ i ∈ s, win (t i) y
  have h := double_le xs f (fun _ => 2*((s.card:ℝ)-1)) (fun _ => rfl)
    (fun y hy => by
      simpa only [double, f, both, Finset.sum_add_distrib] using per y hy)
  rw [avg_constant] at h
  have lin (u : Finset ι) :
      avg xs (fun y => ∑ i ∈ u, win (t i) y) 0 = ∑ i ∈ u, avg xs (win (t i)) 0 := by
    induction u using Finset.induction_on with
    | empty => simp [avg_constant]
    | @insert i u hi ih => simp only [Finset.sum_insert hi, avg_add, ih]
  change 2*avg xs (fun y => ∑ i ∈ s, win (t i) y) 0 ≤ _ at h
  rw [lin] at h
  linarith


end
#check lastTwoCharge
#check zeroPrice
#check phaseDistance
#check groupWeight
#check groupCost
#print axioms lastTwoCharge
#print axioms zeroPrice
#print axioms phaseDistance
#print axioms groupWeight
#print axioms groupCost
end HP
