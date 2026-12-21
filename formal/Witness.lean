import formal.Statement
namespace HP
open Pilot
noncomputable section

theorem miss (n : ℕ) (w t x : ℝ) (hw : 0 ≤ w) (h : x + n*w ≤ t) :
    avg (List.replicate n w) (win t) x = 0 := by
  induction n generalizing x with
  | zero =>
    rw [List.replicate_zero,avg,win,if_neg]
    simpa using not_lt_of_ge h
  | succ n ih =>
    rw [Nat.cast_succ] at h
    rw [List.replicate_succ,avg,ih _ (by linarith),ih _ (by linarith)]
    norm_num

theorem onlyPlus (n : ℕ) (w t x : ℝ) (hw : 0 ≤ w)
    (h : x + n*w - 2*w ≤ t) (g : t < x + n*w) :
    avg (List.replicate n w) (win t) x = 1/2^n := by
  induction n generalizing x with
  | zero =>
    rw [List.replicate_zero,avg,win,if_pos (by simpa using g)]
    norm_num
  | succ n ih =>
    rw [Nat.cast_succ] at h g
    rw [List.replicate_succ,avg,ih _ (by linarith) (by linarith),
        miss _ _ _ _ hw (by linarith),pow_succ,add_zero,div_mul_eq_div_div]

theorem oneMinus (n : ℕ) (w t x : ℝ) (hw : 0 ≤ w)
    (h : x+n*w-4*w ≤ t) (g : t < x+n*w-2*w) :
    avg (List.replicate n w) (win t) x = (n+1:ℝ)/2^n := by
  induction n generalizing x with
  | zero =>
    rw [List.replicate_zero,avg,win,if_pos (by simp at g; linarith)]
    norm_num
  | succ n ih =>
    rw [Nat.cast_succ] at h g
    rw [List.replicate_succ,avg,ih _ (by linarith) (by linarith),
        onlyPlus _ _ _ _ hw (by linarith) (by linarith),pow_succ,Nat.cast_succ,
        div_mul_eq_div_div,← add_div]

theorem energyRep (n : ℕ) (w : ℝ) : energy (List.replicate n w) = n*w^2 := by
  induction n with
  | zero => simp [energy]
  | succ n ih => rw [List.replicate_succ,energy,ih,Nat.cast_succ];ring

theorem lower2 (t : ℝ) (lo : Real.sqrt 2 ≤ t) (hi : t < Real.sqrt 3) :
    1/8 ≤ F t := by
  let w := Real.sqrt 3 / 3
  have w0 : 0 ≤ w := by unfold w; positivity
  have w2 : w^2=1/3 := by
    unfold w
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have e : energy (List.replicate 3 w) = 1 := by rw [energyRep,w2]; norm_num
  have st : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have h : w ≤ 1 := by nlinarith
  have h' : Real.sqrt 3 = 3*w := by unfold w; ring
  have b := attain (t:=t) e
  rw [onlyPlus _ _ _ _ w0 (by norm_num;linarith) (by norm_num;linarith)] at b
  norm_num at b
  exact b

theorem lower3 (t : ℝ) (lo : Real.sqrt 3 ≤ t) (hi : t < 2) :
    1/16 ≤ F t := by
  have e : energy (List.replicate 4 (1/2)) = 1 := by rw [energyRep];norm_num
  have st : 1 ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have b := attain (t:=t) e
  rw [onlyPlus _ _ _ _ (by norm_num) (by norm_num;linarith) (by norm_num;linarith)] at b
  norm_num at b
  exact b

theorem lower4 : 9/256 ≤ F 2 := by
  let w := Real.sqrt 2 / 4
  have w0 : 0 ≤ w := by unfold w; positivity
  have w2 : w^2=1/8 := by
    unfold w
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have e : energy (List.replicate 8 w) = 1 := by rw [energyRep,w2]; norm_num
  have b := attain (t:=2) e
  rw [oneMinus _ _ _ _ w0 (by norm_num;nlinarith) (by norm_num;nlinarith)] at b
  norm_num at b
  exact b

theorem exact_iff :
    Conjecture61 ↔ Upper (Real.sqrt 2) (1/8) ∧ Upper (Real.sqrt 3) (1/16) ∧ Upper 2 (9/256) := by
  rw [Conjecture61,upper_iff,upper_iff,upper_iff]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a.le,b.le,c.le⟩
  · rintro ⟨a,b,c⟩
    exact ⟨a.antisymm (lower2 _ le_rfl (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))),
      b.antisymm (lower3 _ le_rfl ((Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num))),
      c.antisymm lower4⟩

theorem intervals (h : Conjecture61) :
    (∀ x : ℝ, Real.sqrt 2 ≤ x → x < Real.sqrt 3 → F x = 1/8) ∧
    (∀ x : ℝ, Real.sqrt 3 ≤ x → x < 2 → F x = 1/16) := by
  obtain ⟨u,v,_⟩ := h
  exact ⟨fun x a b => ((antitone a).trans u.le).antisymm (lower2 x a b),
    fun x a b => ((antitone a).trans v.le).antisymm (lower3 x a b)⟩
end
end HP
