import formal.Witness
open Pilot
namespace HP
noncomputable section

def Sorted (a : List ℝ) : Prop :=
  a.Pairwise (· ≥ ·) ∧ ∀ x ∈ a, 0 ≤ x

def ScaleBound (k c : ℝ) (a : List ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → k * energy a ≤ t^2 → avg a (win t) 0 ≤ c

theorem energyAppend (a b : List ℝ) : energy (a++b) = energy a + energy b := by
  induction a with
  | nil => simp [energy]
  | cons x a ih => simp only [List.cons_append,energy,ih,add_assoc]

theorem avgPerm {a b : List ℝ} (h : a.Perm b) (f : ℝ → ℝ) (z : ℝ) :
    avg a f z = avg b f z := by
  induction h generalizing z with
  | nil => rfl
  | cons x _ ih => rw [avg, avg, ih, ih]
  | swap x y a =>
    simp only [avg]
    rw [show z+y+x=z+x+y by ring,show z+y-x=z-x+y by ring,
        show z-y+x=z+x-y by ring,show z-y-x=z-x-y by ring]
    ring
  | trans _ _ h₁ h₂ => exact (h₁ z).trans (h₂ z)

theorem energyPerm {a b : List ℝ} (h : a.Perm b) :
    energy a = energy b := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [energy,energy,ih]
  | swap x y a => simp only [energy];ring
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem absAvg (a : List ℝ) (f : ℝ → ℝ) (z : ℝ) :
    avg (a.map (fun x => |x|)) f z = avg a f z := by
  induction a generalizing z with
  | nil => rfl
  | cons x a ih =>
    rw [List.map_cons,avg,avg,ih,ih]
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,← sub_eq_add_neg,sub_neg_eq_add,add_comm]

theorem absEnergy (a : List ℝ) : energy (a.map (fun x => |x|)) = energy a := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.map_cons,energy,energy,sq_abs,ih]

theorem sortedCopy (a : List ℝ) :
    ∃ b : List ℝ, Sorted b ∧ b.length = a.length ∧ energy b = energy a ∧
       ∀ f x, avg b f x = avg a f x := by
  let t := a.map (fun x => |x|)
  let b := t.insertionSort (· ≥ ·)
  have h : b.Perm t := List.perm_insertionSort _ _
  have hl : b.length = a.length := by rw [h.length_eq,List.length_map]
  refine ⟨b,⟨List.sorted_insertionSort _ _,?_⟩,hl,(energyPerm h).trans (absEnergy a),?_⟩
  · intro x hx
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp (h.mem_iff.mp hx)
    exact abs_nonneg _
  · exact fun f z => (avgPerm h f z).trans (absAvg a f z)

theorem energyShift (a : List ℝ) (y : ℝ) :
    energy (a.map (fun x => x-y)) = energy a - 2*y*a.sum + a.length*y^2 := by
  induction a with
  | nil => simp [energy]
  | cons x a ih =>
    rw [List.map_cons,energy,energy,ih,List.sum_cons,List.length_cons,Nat.cast_succ]
    ring

theorem sumShift (a : List ℝ) (y : ℝ) :
    (a.map (fun x => x-y)).sum = a.sum - a.length*y := by
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,ih,List.length_cons,Nat.cast_succ]
    ring

theorem cauchy (a : List ℝ) : a.sum ^ 2 ≤ (a.length:ℝ) * energy a := by
  by_cases h : a.length=0
  · rw [List.length_eq_zero_iff.mp h];simp [energy]
  have hn : 0 < (a.length:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hs := energy_nonneg (a.map (fun x => x-a.sum/(a.length:ℝ)))
  rw [energyShift] at hs
  let q := a.sum / (a.length:ℝ)
  have hu : q * (a.length:ℝ) = a.sum := div_mul_cancel₀ _ hn.ne'
  have hh := mul_nonneg hs hn.le
  change 0 ≤ (energy a - 2*q*a.sum + (a.length:ℝ)*q^2)*a.length at hh
  rw [← hu] at hh ⊢
  linarith

theorem avgLeSum (a : List ℝ) (pos : ∀ b ∈ a, 0 ≤ b) (t x : ℝ)
    (h : x + a.sum ≤ t) : avg a (win t) x = 0 := by
  induction a generalizing x with
  | nil => simp [avg,win,not_lt.mpr (show x ≤ t by simpa using h)]
  | cons y a ih =>
    have hy := pos y (by simp)
    have hp : ∀ b ∈ a, 0 ≤ b := fun b hb => pos b (List.mem_cons_of_mem _ hb)
    rw [List.sum_cons] at h
    rw [avg,ih hp _ (by linarith),ih hp _ (by linarith)]
    norm_num

theorem scaleEnergy (a : List ℝ) (r : ℝ) :
    energy (a.map (fun x => r*x)) = r^2 * energy a := by
  induction a with
  | nil => simp [energy]
  | cons x a ih => rw [List.map_cons,energy,energy,ih];ring

theorem scaleProb (a : List ℝ) (r : ℝ) (hr : 0 < r) (t x : ℝ) :
    avg (a.map (fun z => r*z)) (win (r*t)) (r*x) = avg a (win t) x := by
  induction a generalizing x with
  | nil => simp [avg,win,mul_lt_mul_iff_of_pos_left hr]
  | cons y a ih => rw [List.map_cons,avg,avg,← mul_add,← mul_sub,ih,ih]

theorem normalize {a : List ℝ} {k c : ℝ} (hc : 0 ≤ c)
    (ub : ∀ b : List ℝ, b.length = a.length → energy b = 1 →
          avg b (win (Real.sqrt k)) 0 ≤ c) : ScaleBound k c a := by
  intro t ht he
  rcases (energy_nonneg a).eq_or_lt with hz|hz
  · obtain ⟨b,hb,_,be,ha⟩ := sortedCopy a
    rw [← ha,avgLeSum b hb.2]
    · exact hc
    · have h := cauchy b
      rw [be,← hz,mul_zero] at h
      nlinarith
  let r := (Real.sqrt (energy a))⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hz)
  have eq : r^2 * energy a = 1 := by
    dsimp [r]
    rw [inv_pow,Real.sq_sqrt hz.le,inv_mul_cancel₀ hz.ne']
  have ht' : Real.sqrt k ≤ r*t := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg hr.le ht.le,?_⟩
    calc k = r^2*(k*energy a) := by rw [mul_left_comm,eq,mul_one]
         _ ≤ r^2*t^2 := mul_le_mul_of_nonneg_left he (sq_nonneg _)
         _ = _ := (mul_pow _ _ _).symm
  have h := ub (a.map (fun x => r*x)) (List.length_map _) ((scaleEnergy _ _).trans eq)
  rw [← scaleProb a r hr, mul_zero]
  exact (avg_mono _ _ _ (fun x => win_le (by linarith only [ht'])) _).trans h
end
end HP
