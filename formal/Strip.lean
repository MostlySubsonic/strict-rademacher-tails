import formal.Central
namespace HP
open Pilot
noncomputable section

theorem balance (a : List ℝ) : 2*avg a (win 1) 0 + avg a center 0 = 1 := by
  have h : (fun y => double (win 1) y + center y) = (fun _ => (1:ℝ)) := by
    funext y
    unfold double win center
    split <;> split <;> split
    all_goals first | linarith | rename_i h;push_neg at h;linarith [h (by linarith)]
  have u := congrArg (fun f => avg a f 0) h
  dsimp only at u
  rw [avg_add,doubled,avg_constant] at u
  exact u

theorem large_gain (a : List ℝ) (g : ℝ) (hg : 16 ≤ g) (hv : energy a ≤ g) :
    32*avg a (win g) 0 ≤ 1/(4*energy a+2) := by
  have gp : 0 < g := by linarith
  have w (x : ℝ) : g^(2*8)*double (win g) x ≤ x^(2*8) := by
    change g^(2*8)*both g x ≤ _
    by_cases h : g < |x|
    · apply (mul_le_mul_of_nonneg_left (both_small g x gp.le)
        (by positivity : 0 ≤ g^(2*8))).trans
      rw [mul_one]
      exact (pow_le_pow_left₀ gp.le h.le _).trans_eq (by rw [pow_mul,pow_mul,sq_abs])
    · have v := abs_le.mp (le_of_not_gt h)
      rw [both,win,win,if_neg (not_lt.mpr v.2),if_neg (by linarith [v.1]),add_zero,mul_zero]
      rw [pow_mul];exact pow_nonneg (sq_nonneg x) _
  have h := (avg_mono a _ _ w 0).trans (moment a 8)
  rw [avg_scale,doubled,show oddFactor 8=2027025 by decide,Nat.cast_ofNat] at h
  norm_num at h
  have hv' := pow_le_pow_left₀ (energy_nonneg a) hv 8
  have hp : 0 < 4*energy a+2 := by linarith [energy_nonneg a]
  have h1 : 2*g^8*avg a (win g) 0 ≤ 2027025 := by
    apply le_of_mul_le_mul_left _ (show 0 < g^8 by positivity)
    linarith only [h,hv']
  have hw := pow_le_pow_left₀ (show (0:ℝ) ≤ 16 by norm_num) hg 7
  have h2 : 16*2027025*(4*energy a+2) ≤ g^8 := by
    linarith only [mul_le_mul_of_nonneg_right hw gp.le,hv,hg]
  apply (le_div_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ (show 0 < g^8 by positivity)
  linarith only [mul_le_mul_of_nonneg_right h1 hp.le,h2]

theorem strip (h a : List ℝ) (t g : ℝ) (hl : h.length ≤ 4)
    (hp : ∀ x ∈ h, 0 ≤ x) (ha : ∀ x ∈ a, 0 ≤ x ∧ x ≤ 1)
    (ht : t = h.sum+1) (hc : (h.length:ℝ) * energy (h++a) ≤ t^2)
    (hg : 16 ≤ g)
    (gg : g ≤ energy a ∨ ∀ x ∈ h, g ≤ 1+2*x) :
    2^(h.length+1) * avg (h++a) (win t) 0 ≤ 1 := by
  let z := max g (energy a)
  have hz : 16 ≤ z := hg.trans (le_max_left _ _)
  have hb : ∀ b ∈ h, h.sum-t-2*b ≤ -z := by
    intro b mem
    have perm := List.perm_cons_erase mem
    let l := h.erase b
    have eq : h.length = ((b+1)::l).length := perm.length_eq
    have cs := cauchy ((b+1)::l)
    rw [← eq,List.sum_cons,energy] at cs
    have sq : b+1+l.sum = t := by rw [ht,perm.sum_eq,List.sum_cons];dsimp [l];ring
    rw [sq] at cs
    rw [energyAppend,energyPerm perm,energy] at hc
    have len : 0 < (h.length:ℝ) := by rw [eq,List.length_cons];positivity
    have he := le_of_mul_le_mul_left (hc.trans cs) len
    have w : energy a ≤ 1+2*b := by dsimp [l] at he;linarith
    have r : z ≤ 1+2*b := max_le (gg.elim (·.trans w) (fun u => u _ mem)) w
    linarith
  have cmp := avg_mono a _ _ (fun x => rest_small h hp _ z x hb) 0
  rw [avg_scale] at cmp
  have q : (2:ℝ)^h.length ≤ 16 :=
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hl).trans (by norm_num)
  have p : 0 ≤ avg a (win z) 0 := by
    simpa only [avg_constant] using avg_mono a (fun _ => 0) _ (win_nonneg z) 0
  have cost := (large_gain a z hz (le_max_right _ _)).trans (central a ha)
  have take := balance a
  have rel := rows_avg h a (h.sum-t) 0
  have rr : rows h (h.sum-t) = fun x => win 1 x + rest h (h.sum-t) x := by
    funext x
    rw [rows_rest,show -(h.sum-t)=1 by linarith]
  rw [rr,avg_add,sub_sub_cancel] at rel
  rw [pow_succ]
  linarith only [cost,take,rel,cmp,mul_le_mul_of_nonneg_right q p]
end
end HP
