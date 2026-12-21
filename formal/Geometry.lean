import formal.Account

namespace HP
open Pilot
noncomputable section

theorem pairs_of_perm (a : List ℝ) (d g : ℝ)
    (h : ∀ (x y : ℝ) (l : List ℝ), a.Perm (x::y::l) → d-2*x-2*y ≤ -g) : Pairs a d g := by
  induction a with
  | nil => exact List.Pairwise.nil
  | cons b a ih =>
    apply List.pairwise_cons.mpr
    constructor
    · intro y hy
      exact h b y _ ((List.perm_cons_erase hy).cons b)
    · apply ih
      intro x y l hp
      exact h x y (b::l) (((hp.cons b).trans (List.Perm.swap x b _)).trans
        ((List.Perm.swap y b l).cons x))

theorem sumCap (l : List ℝ) (b : ℝ) (h : ∀ u ∈ l, u ≤ b) : l.sum ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h' := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [List.sum_cons,List.length_cons,Nat.cast_succ]
    linarith [h x (List.mem_cons_self ..)]

/-- With at least two flips the deficit is at least 7/2 times
the least singleton surplus for heads of size seven or eight. -/
theorem pair_separation (a : List ℝ) (b k t : ℝ) (ht : 0 < t)
    (hb : ∀ u ∈ a, u ≤ b) (he : k*energy a ≤ t^2)
    (hm : (a.length = 7 ∧ k=3) ∨ (a.length = 8 ∧ k=4)) :
    Pairs a (a.sum-t) (7/2*(a.sum-t-2*b)) := by
  apply pairs_of_perm
  intro x y l perm
  have hs := sumCap l b (fun u hu =>
    hb u (perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))))
  rw [perm.sum_eq,List.sum_cons,List.sum_cons]
  rw [energyPerm perm,energy,energy] at he
  rw [perm.length_eq,List.length_cons,List.length_cons] at hm
  have w (c : ℝ) := energy_nonneg (l.map (· - c))
  simp only [energyShift] at w
  apply le_of_mul_le_mul_left _ ht
  rcases hm with ⟨hl,rfl⟩|⟨hl,rfl⟩
  · have len : l.length = 5 := by omega
    rw [len,Nat.cast_ofNat] at hs w
    linarith only [he,w (31*t/135),sq_nonneg (x-5*t/27),sq_nonneg (y-5*t/27),
      mul_le_mul_of_nonneg_left hs ht.le,sq_nonneg t]
  · have len : l.length = 6 := by omega
    rw [len,Nat.cast_ofNat] at hs w
    linarith only [he,w (5*t/27),sq_nonneg (x-5*t/36),sq_nonneg (y-5*t/36),
      mul_le_mul_of_nonneg_left hs ht.le,sq_nonneg t]

theorem deep (b : ℝ) (a xs : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x) (ho : Sorted xs)
    (k t : ℝ) (ht : 0 < t) (hb : ∀ u ∈ a, u ≤ b)
    (hm : ((b::a).length = 7 ∧ k=3) ∨ ((b::a).length = 8 ∧ k=4))
    (he : k*energy ((b::a)++xs) ≤ t^2)
    (hr : 2*Real.sqrt (energy xs) ≤ (b::a).sum-t-2*b) :
    2^(b::a).length * avg ((b::a)++xs) (win t) 0 ≤ (b::a).length + (1:ℝ) := by
  have hk : 0 ≤ k := by rcases hm with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have h : ∀ u ∈ b::a, u ≤ b := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact le_rfl
    · exact hb _ hu
  rw [energyAppend] at he
  have he' : k*energy (b::a) ≤ t^2 := by linarith [mul_nonneg hk (energy_nonneg xs)]
  have v := pair_separation (b::a) b k t ht h he' hm
  have h0 := Real.sqrt_nonneg (energy xs)
  have len : (b::a).length ≤ 8 := by rcases hm with ⟨l,_⟩|⟨l,_⟩ <;> omega
  apply covered b a xs ha ho len t _ _ v (by exact (by linarith : 0 ≤ (b::a).sum-t-2*b))
    le_rfl (by linarith)
  have hl := pow_le_pow_left₀ (show 0 ≤ 2*Real.sqrt (energy xs) by linarith) hr 2
  rw [mul_pow,Real.sq_sqrt (energy_nonneg xs)] at hl
  linarith [energy_nonneg xs]

end
end HP
