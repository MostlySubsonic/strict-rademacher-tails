import formal.Reduce
namespace HP
open Pilot
noncomputable section

def Three (xs : List ℝ) : Prop :=
  ScaleBound 2 (1/8) xs ∧ ScaleBound 3 (1/16) xs ∧ ScaleBound 4 (9/256) xs

def Region (k : ℕ) (c : ℝ) : Prop :=
  ∀ a : List ℝ, Sorted a → energy a = 1 → k+1 < a.length →
    (a.take (k+1)).sum < Real.sqrt k →
    (∀ b : List ℝ, b.length < a.length → Three b) →
    avg a (win (Real.sqrt k)) 0 ≤ c

private theorem oneStep (k : ℕ) (c : ℝ) (hk : 1 ≤ k) (hc : 0 ≤ c)
    (hb : 1 ≤ 2^(k+1)*c) (sub : Region k c) (proj : ∀ x, Three x → ScaleBound k c x)
    (a : List ℝ) (ih : ∀ x : List ℝ, x.length < a.length → Three x) :
    ScaleBound k c a := by
  have kr : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have kp : 0 < (k:ℝ) := by linarith
  have ht := Real.sqrt_pos.mpr kp
  apply normalize hc
  intro b lb eb
  obtain ⟨z,ho,lz,ez,pr⟩ := sortedCopy b
  rw [← pr]
  have en := ez.trans eb
  have sh (x : List ℝ) (hl : x.length < z.length) : Three x := by
    rw [lz,lb] at hl
    exact ih x hl
  by_cases big : Real.sqrt k ≤ (z.take (k+1)).sum
  · have hp : k+1 ≤ z.length ∨ z.length ≤ k := by omega
    rcases hp with hp | hp
    · have le : (z.take (k+1)).length=k+1 := by simp [List.length_take,hp]
      have sorted : Sorted (z.drop (k+1)) :=
        ⟨ho.1.drop,fun x hx => ho.2 _ (List.mem_of_mem_drop hx)⟩
      have full := List.take_append_drop (k+1) z
      rw [← full]
      apply stop _ _ _ _ _ kr ht _ _ big _ sorted
      · rw [full];exact fun x hx => proj x (sh x hx)
      · rw [full,en,mul_one,Real.sq_sqrt kp.le]
      · rw [le,Nat.cast_succ]
      · rwa [le]
    · have cs := cauchy z
      rw [en,mul_one] at cs
      have lr : (z.length:ℝ) ≤ k := by exact_mod_cast hp
      have sm : z.sum ≤ Real.sqrt k := by
        nlinarith [Real.sq_sqrt kp.le, Real.sqrt_nonneg (k:ℝ)]
      rw [avgLeSum z ho.2 _ _ (by simpa using sm)]
      exact hc
  · rcases le_or_gt z.length (k+1) with hlen|hlen
    · have hs : z.sum < Real.sqrt k := by
        simpa [List.take_of_length_le hlen] using not_le.mp big
      rw [avgLeSum z ho.2 _ _ (by simpa using hs.le)]
      exact hc
    · exact sub z ho en hlen (not_le.mp big) sh

theorem jointReduction (h₂ : Region 2 (1/8)) (h₃ : Region 3 (1/16))
    (h₄ : Region 4 (9/256)) : Conjecture61 := by
  have h (n : ℕ) : ∀ a : List ℝ, a.length = n → Three a := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a l
      have sh (b : List ℝ) (hl : b.length < a.length) : Three b :=
        ih b.length (by omega) b rfl
      exact ⟨oneStep 2 _ (by decide) (by norm_num) (by norm_num) h₂
          (by norm_num; exact fun _ h => h.1) a sh,
        oneStep 3 _ (by decide) (by norm_num) (by norm_num) h₃
          (by norm_num; exact fun _ h => h.2.1) a sh,
        oneStep 4 _ (by decide) (by norm_num) (by norm_num) h₄
          (by norm_num; exact fun _ h => h.2.2) a sh⟩
  apply reduction.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro a _ en _ _ _
    exact (h _ a rfl).1 _ (by norm_num)
      (by rw [en,Real.sq_sqrt (by norm_num)]; norm_num)
  · intro a _ en _ _ _
    exact (h _ a rfl).2.1 _ (by norm_num)
      (by rw [en,Real.sq_sqrt (by norm_num)]; norm_num)
  · intro a _ en _ _ _
    exact (h _ a rfl).2.2 _ (by norm_num)
      (by rw [en,Real.sq_sqrt (by norm_num)]; norm_num)

/-- Three artificial signs give a strict-tail comparison on one common list. -/
theorem threeForOne (xs : List ℝ) (a x t : ℝ) (he : energy xs = 1)
    (hp : 0 < 2*a+x+t)
    (hq : 2*(2*(a+t)^2+(x+t)^2+4) ≤ (2*a+x+t)^2)
    (ih : ScaleBound 2 (1/8) ((a+t)/2 :: (a+t)/2 :: (x+t)/2 :: xs)) :
    2*avg xs (win a) 0 + avg xs (win x) 0 ≤ avg xs (Pilot.ge t) 0 := by
  let b := (a+t)/2
  let c := (x+t)/2
  let u := (2*a+x+t)/2
  have h := ih u (by unfold u; linarith) (by
    simp only [energy,he,u]
    linarith)
  have e := expand xs b b c u t (by unfold u b c; ring)
  have nn (s y : ℝ) : 0 ≤ win s y := by unfold win; split <;> norm_num
  have l : avg xs (fun y => win (-t) (-y) + win a y + win a y + win x y) 0 ≤
      avg xs (cost b b c t) 0 := by
    apply avg_mono
    intro y
    unfold cost
    rw [show 2*b-t = a by unfold b; ring, show 2*c-t = x by unfold c; ring]
    linarith only [nn (2*(b+b)-t) y, nn (2*(b+c)-t) y, nn (2*(b+b+c)-t) y]
  have r : avg xs (fun y => win (-t) (-y) + Pilot.ge t y) 0 = 1 := by
    rw [show (fun y => win (-t) (-y) + Pilot.ge t y) = (fun _ : ℝ => (1:ℝ)) by
      funext y
      unfold win Pilot.ge
      split <;> split <;> linarith]
    exact avg_constant xs 1 0
  simp only [avg_add] at r l
  linarith only [l,r,e,h]

#check jointReduction
#print axioms jointReduction
#check threeForOne
#print axioms threeForOne
end
end HP
