import formal.Conditional
namespace HP
open Pilot
noncomputable section

def center (x : ℝ) : ℝ := if -1 ≤ x ∧ x ≤ 1 then 1 else 0
def crosses (x y : ℝ) : ℝ :=
  if (1 < x+y ∧ x-y < -1) ∨ (x+y < -1 ∧ 1 < x-y) then 1 else 0

theorem path_step (x b y : ℝ) (hb : -1 ≤ b ∧ b ≤ 1) :
    crosses x (b+y) ≤ crosses (x+b) y + center (x+b-y) := by
  unfold crosses center
  split
  next h =>
    split
    · split <;> norm_num
    next h' =>
      split
      · norm_num
      next h'' =>
        push_neg at h' h''
        rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
        · have r := h'.1 (by linarith)
          linarith [h'' r]
        · have r := h'.2 (by linarith)
          linarith [h'' (by linarith)]
  · split <;> split <;> norm_num

theorem crossing_avg (a : List ℝ) (ha : ∀ b ∈ a, -1 ≤ b ∧ b ≤ 1) (x : ℝ) :
    avg a (crosses x) 0 ≤ a.length * avg a center x := by
  induction a generalizing x with
  | nil =>
    simp only [avg,crosses,List.length_nil,Nat.cast_zero,zero_mul]
    split
    · rename_i h
      rcases h with h|h <;> linarith
    · exact le_rfl
  | cons b a ih =>
    have hb := ha _ (List.mem_cons_self ..)
    have ha' := fun y hy => ha y (List.mem_cons_of_mem _ hy)
    have side (w : ℝ) (hw : -1 ≤ w ∧ w ≤ 1) :
        avg a (crosses x) w ≤ (a.length+1:ℝ)*avg a center (x+w) := by
      have m := avg_mono a _ _ (path_step x w · hw) 0
      have v : (fun y => center (x+w-y)) = (fun y => (fun z => center (x+w+z)) (-y)) :=
        by funext; simp only [sub_eq_add_neg]
      rw [trans,add_zero,avg_add,v,mirror a (fun z => center (x+w+z)),
        neg_zero,trans,add_zero] at m
      linarith [ih ha' (x+w)]
    rw [avg,avg,List.length_cons,Nat.cast_succ,zero_add,zero_sub,sub_eq_add_neg]
    linarith [side b hb,side (-b) (by constructor <;> linarith)]

theorem central_path (a : List ℝ) (ha : ∀ b ∈ a, 0 ≤ b ∧ b ≤ 1) :
    1 ≤ (a.length+1:ℝ)*avg a center 0 := by
  have e : (fun x => crosses 0 x + center x) = (fun _ => (1:ℝ)) := by
    funext x
    unfold crosses center
    split
    next h =>
      split
      · rcases h with h|h <;> linarith
      · norm_num
    next h =>
      split
      · norm_num
      next he =>
        push_neg at h he
        by_cases hx : -1 ≤ x
        · linarith [he hx,h.1 (by linarith [he hx])]
        · linarith [h.2 (by linarith)]
  have eq := congrArg (fun f => avg a f 0) e
  dsimp only at eq
  rw [avg_add,avg_constant] at eq
  have h := crossing_avg a (fun b hb =>
    ⟨le_trans (by norm_num) (ha b hb).1,(ha b hb).2⟩) 0
  linarith

theorem long (a : List ℝ) (h : ∀ b ∈ a, 1 ≤ 2*b) :
    (a.length:ℝ) ≤ 4*energy a := by
  induction a with
  | nil => simp [energy]
  | cons b a ih =>
    rw [List.length_cons,Nat.cast_succ,energy]
    nlinarith [h _ (List.mem_cons_self ..),ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem findPair (a : List ℝ) :
    (a.length:ℝ) ≤ 4*energy a + 1 ∨
      ∃ b c l, a.Perm (b::c::l) ∧ b+c ≤ 1 := by
  induction a with
  | nil => left;simp [energy]
  | cons b a ih =>
    by_cases low : 2*b ≤ 1
    · by_cases sm : ∃ c ∈ a, b+c ≤ 1
      · obtain ⟨c,hc,h⟩ := sm
        exact .inr ⟨b,c,_,(List.perm_cons_erase hc).cons b,h⟩
      · push_neg at sm
        left
        rw [List.length_cons,Nat.cast_succ,energy]
        nlinarith [long a (fun y hy => by linarith [sm y hy])]
    · rcases ih with ih|⟨u,v,l,hp,hs⟩
      · left
        rw [List.length_cons,Nat.cast_succ,energy]
        nlinarith
      · exact .inr ⟨u,v,b::l,(((hp.cons b).trans (List.Perm.swap u b _)).trans
          ((List.Perm.swap v b l).cons u)),hs⟩

theorem reciprocal (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    1 / ((p+q)/2) ≤ (1/p+1/q)/2 := by
  rw [div_le_iff₀ (by positivity : 0 < (p+q)/2)]
  apply le_of_mul_le_mul_left _ (mul_pos hp hq)
  have ep := div_mul_cancel₀ (1:ℝ) hp.ne'
  have eq := div_mul_cancel₀ (1:ℝ) hq.ne'
  linarith only [congrArg (fun z => z*(q*(p+q))) ep,
    congrArg (fun z => z*(p*(p+q))) eq,sq_nonneg (p-q)]

theorem merge (a : List ℝ) (b c : ℝ) :
    avg (b::c::a) center 0 =
      (avg ((b+c)::a) center 0 + avg (|b-c|::a) center 0)/2 := by
  have h (x : ℝ) : avg (|x|::a) center 0 = avg (x::a) center 0 := by
    rcases le_total 0 x with u|u
    · rw [abs_of_nonneg u]
    · rw [abs_of_nonpos u,avg,avg,sub_neg_eq_add,← sub_eq_add_neg,add_comm]
  rw [h]
  simp only [avg,zero_add,zero_sub,neg_sub,show -b+c=c-b by ring,show -b-c=-(b+c) by ring]
  ring

theorem central (a : List ℝ) (ha : ∀ b ∈ a, 0 ≤ b ∧ b ≤ 1) :
    1/(4*energy a+2) ≤ avg a center 0 := by
  suffices aux : ∀ n : ℕ, ∀ a : List ℝ, a.length=n → (∀ b ∈ a, 0 ≤ b ∧ b ≤ 1) →
      1/(4*energy a+2) ≤ avg a center 0 from aux _ a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a hn ha
    rcases findPair a with short|⟨b,c,l,h,sm⟩
    · have hp := energy_nonneg a
      apply (div_le_iff₀ (by positivity : 0 < 4*energy a+2)).mpr
      have hc : 0 ≤ avg a center 0 := by
        conv => lhs; rw [← avg_constant a 0 0]
        apply avg_mono
        intro y;unfold center;split <;> norm_num
      linarith [central_path a ha,mul_le_mul_of_nonneg_right short hc]
    · have u (x : ℝ) (hx : x ∈ b::c::l) := ha x (h.mem_iff.mpr hx)
      have hb := u b (by simp)
      have hc := u c (by simp)
      have v (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
          1/(4*energy (x::l)+2) ≤ avg (x::l) center 0 := by
        have hl := h.length_eq
        simp only [List.length_cons] at hl
        apply ih (x::l).length (by rw [List.length_cons];omega) _ rfl
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact u y (by simp [hy])
      have r (x : ℝ) : 0 < 4*energy (x::l)+2 := by linarith [energy_nonneg (x::l)]
      have e : 4*energy a+2 = ((4*energy ((b+c)::l)+2)+(4*energy (|b-c|::l)+2))/2 := by
        rw [energyPerm h]
        simp only [energy,sq_abs]
        ring
      rw [avgPerm h,merge,e]
      apply (reciprocal _ _ (r _) (r _)).trans
      exact div_le_div_of_nonneg_right (add_le_add (v _ ⟨by linarith,sm⟩)
        (v _ ⟨abs_nonneg _,abs_le.mpr ⟨by linarith,by linarith⟩⟩)) (by norm_num)

end
end HP
