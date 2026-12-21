import formal.Stop
namespace HP
open Pilot
noncomputable section

def Below (k : ℕ) (c : ℝ) : Prop :=
  ∀ a : List ℝ, Sorted a → energy a = 1 → k+1 < a.length →
    (a.take (k+1)).sum < Real.sqrt k →
    (∀ b : List ℝ, b.length < a.length → ScaleBound k c b) →
    avg a (win (Real.sqrt k)) 0 ≤ c

theorem reduce (k : ℕ) (c : ℝ) (hk : 1 ≤ k) (hc : 0 ≤ c) (hb : 1 ≤ 2^(k+1)*c)
    (sub : Below k c) : ∀ a, ScaleBound k c a := by
  have kr : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have kp : 0 < (k:ℝ) := by linarith
  have ht := Real.sqrt_pos.mpr kp
  have h : ∀ n : ℕ, ∀ a : List ℝ, a.length = n → ScaleBound k c a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a len
      apply normalize hc
      intro b lb eb
      obtain ⟨z,ho,lz,ez,pr⟩ := sortedCopy b
      rw [← pr]
      have en := ez.trans eb
      have sh (x : List ℝ) (hl : x.length < z.length) : ScaleBound k c x := by
        rw [lz,lb,len] at hl
        exact ih x.length hl x rfl
      by_cases big : Real.sqrt k ≤ (z.take (k+1)).sum
      · have hp : k+1 ≤ z.length ∨ z.length ≤ k := by omega
        rcases hp with hp | hp
        · have le : (z.take (k+1)).length=k+1 := by simp [List.length_take,hp]
          have sorted : Sorted (z.drop (k+1)) :=
            ⟨ho.1.drop,fun x hx => ho.2 _ (List.mem_of_mem_drop hx)⟩
          have full := List.take_append_drop (k+1) z
          rw [← full]
          apply stop _ _ _ _ _ kr ht _ _ big _ sorted
          · rw [full];exact sh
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
  exact fun a => h _ a rfl

theorem upper_reduce (k : ℕ) (c : ℝ) (hk : 1 ≤ k) (hc : 0 ≤ c) (hb : 1 ≤ 2^(k+1)*c) :
    Upper (Real.sqrt k) c ↔ Below k c := by
  refine ⟨fun u a _ e _ _ _ => u a e, ?_⟩
  intro h a he
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  exact reduce k c hk hc hb h a _ (Real.sqrt_pos.mpr kp)
    (by rw [he,mul_one,Real.sq_sqrt kp.le])

theorem reduction :
    Conjecture61 ↔ Below 2 (1/8) ∧ Below 3 (1/16) ∧ Below 4 (9/256) := by
  have a := upper_reduce 2 (1/8) (by decide) (by norm_num) (by norm_num)
  have b := upper_reduce 3 (1/16) (by decide) (by norm_num) (by norm_num)
  have d := upper_reduce 4 (9/256) (by decide) (by norm_num) (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num only [Nat.cast_ofNat,h4] at a b d
  rw [exact_iff, a, b, d]
end
end HP
