import formal.Rows

namespace HP
open Pilot
noncomputable section

theorem threshold_pos {k t d y s e r : ℝ}
    (hk : 1 ≤ k) (ht : 0 < t) (hd : 0 ≤ d) (hy : d ≤ y)
    (ha : y*(y-d) ≤ s) (hr : 0 ≤ r) (hb : k*(e+s+r) ≤ t^2)
    (cs : (t+d)^2 ≤ (k+1)*e) : 0 < t-k*y := by
  by_contra! hf
  have kp : 0 < k := by linarith
  have t1 : t ≤ k*y := by linarith
  have yp : 0 < y := pos_of_mul_pos_right (ht.trans_le t1) kp.le
  have u : t*(y-d) ≤ k*s := calc
    _ ≤ k*y*(y-d) := mul_le_mul_of_nonneg_right t1 (sub_nonneg.mpr hy)
    _ = k*(y*(y-d)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha kp.le
  have w : k*(t+d)^2 ≤ (k+1)*(t^2 - t*(y-d)) := by
    calc
      _ ≤ k*((k+1)*e) := mul_le_mul_of_nonneg_left cs kp.le
      _ = (k+1)*(k*e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [mul_nonneg kp.le hr]) (by linarith)
  linarith only [w,mul_nonneg (sub_nonneg.mpr t1) ht.le,mul_pos ht yp,
    mul_nonneg (sub_nonneg.mpr hk) (mul_nonneg ht.le hd),mul_nonneg kp.le (sq_nonneg d)]

theorem crossing (as xs : List ℝ) (k c t d y s : ℝ)
    (hk : 1 ≤ k) (ht : 0 < t) (hd : d = as.sum-t) (hp : 0 ≤ d)
    (hm : (as.length:ℝ)=k+1) (hy : d ≤ y) (hs : y*(y-d) ≤ s)
    (he : k*(energy as+s+energy xs) ≤ t^2)
    (ih : ScaleBound k c (as.map (· - y) ++ xs)) :
    avg xs (pay as d) y ≤ 2^as.length*c := by
  let bs := as.map (· - y)
  have cs := cauchy as
  rw [hm,show as.sum=t+d by linarith] at cs
  have ht' := threshold_pos hk ht hp hy hs (energy_nonneg xs) he cs
  have yp : 0 ≤ y := hp.trans hy
  have hs' : energy (bs++xs) ≤ energy as+s+energy xs-2*y*t+k*y^2 := by
    unfold bs
    rw [energyAppend,energyShift,hm,show as.sum=t+d by linarith]
    linarith [mul_nonneg yp hp]
  have he' : k*energy (bs++xs) ≤ (t-k*y)^2 := by
    linarith only [he,mul_le_mul_of_nonneg_left hs' (show 0 ≤ k by linarith)]
  have ht'' : bs.sum-(d-y)=t-k*y := by
    unfold bs
    rw [sumShift,hm]
    linarith
  have h : avg xs (fun x => pay as d (y+x)) 0 ≤ avg xs (pay bs (d-y)) 0 :=
    avg_mono _ _ _ (pay_shift as d y · yp) _
  rw [trans,add_zero,pay_avg,ht'',show bs.length=as.length from List.length_map _] at h
  exact h.trans (mul_le_mul_of_nonneg_left (ih _ ht' he') (by positivity))

theorem stopWalk (as : List ℝ) (k c t d : ℝ)
    (hk : 1 ≤ k) (ht : 0 < t) (hd : d=as.sum-t) (hp : 0 ≤ d)
    (hm : (as.length:ℝ)=k+1) (ha : ∀ a ∈ as, d ≤ a) (hb : 1 ≤ 2^as.length*c)
    (n : ℕ) (ih : ∀ a : List ℝ, a.length < n → ScaleBound k c a)
    (xs : List ℝ) (y s : ℝ) (hn : as.length+xs.length ≤ n) (ho : Sorted xs)
    (he : k*(energy as+s+energy xs) ≤ t^2)
    (hy : y ≤ d) (hw : ∀ x ∈ xs, y*x ≤ s) :
    avg xs (pay as d) y ≤ 2^as.length*c := by
  induction xs generalizing y s with
  | nil => exact (pay_miss as d y hp ha hy).trans hb
  | cons x xs recH =>
    obtain ⟨ord,pos⟩ := ho
    obtain ⟨hx,hord⟩ := List.pairwise_cons.mp ord
    have px := pos x (List.mem_cons_self ..)
    have hs := hw x (List.mem_cons_self ..)
    have hpos : Sorted xs := ⟨hord,fun z hz => pos z (List.mem_cons_of_mem _ hz)⟩
    rw [List.length_cons] at hn
    rw [energy] at he
    have he' : k*(energy as+(s+x^2)+energy xs) ≤ t^2 := by linarith
    have lo : avg xs (pay as d) (y-x) ≤ 2^as.length*c := by
      apply recH (y-x) (s+x^2) (by omega) hpos he' (by linarith)
      intro b h
      nlinarith [hw b (List.mem_cons_of_mem _ h),mul_nonneg px (hpos.2 b h)]
    have hi : avg xs (pay as d) (y+x) ≤ 2^as.length*c := by
      by_cases hit : d ≤ y+x
      · apply crossing as xs k c t d (y+x) (s+x^2) hk ht hd hp hm hit _ he'
        · apply ih
          simp only [List.length_append,List.length_map]
          omega
        · linarith [mul_nonneg (hp.trans hit) (sub_nonneg.mpr hy)]
      · apply recH (y+x) (s+x^2) (by omega) hpos he' (by linarith)
        intro b h
        linarith [hw b (List.mem_cons_of_mem _ h),mul_nonneg px (sub_nonneg.mpr (hx b h))]
    rw [avg]
    linarith

theorem stop (as xs : List ℝ) (k c t : ℝ) (hk : 1 ≤ k) (ht : 0 < t)
    (he : k * energy (as++xs) ≤ t^2) (hm : (as.length:ℝ) = k+1)
    (hp : t ≤ as.sum) (hb : 1 ≤ 2^as.length*c) (ho : Sorted xs)
    (ih : ∀ a : List ℝ, a.length < (as++xs).length → ScaleBound k c a) :
    avg (as++xs) (win t) 0 ≤ c := by
  rw [energyAppend] at he
  have ha : ∀ a ∈ as, as.sum-t ≤ a := by
    intro a mem
    have p := List.perm_cons_erase mem
    have hl : ((as.erase a).length:ℝ) = k := by
      rw [p.length_eq,List.length_cons,Nat.cast_succ] at hm
      linarith
    have b := cauchy (as.erase a)
    rw [hl] at b
    rw [energyPerm p,energy] at he
    have hn : 0 ≤ k := by linarith
    have h : (as.erase a).sum ≤ t := by
      by_contra! h
      linarith [mul_nonneg hn (sq_nonneg a),mul_nonneg hn (energy_nonneg xs),
        mul_pos (sub_pos.mpr h) (add_pos (ht.trans h) ht)]
    rw [p.sum_eq,List.sum_cons]
    linarith
  have h := stopWalk as k c t (as.sum-t) hk ht rfl (sub_nonneg.mpr hp) hm ha hb
    (as++xs).length ih xs 0 0 (by simp) ho (by simpa using he)
    (sub_nonneg.mpr hp) (by simp)
  rw [pay_avg,sub_sub_cancel] at h
  exact le_of_mul_le_mul_left h (by positivity)
end
end HP
